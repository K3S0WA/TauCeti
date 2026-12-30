#!/usr/bin/env python3
"""Exhaustive Rule-30 goal/have extraction and full-text statement searches.

Reads the accepted exact-base declaration inventory and HEAD sources, and writes
only into this member directory. No fixed identifier vocabulary is used: every
query is the complete whitespace-normalized source goal, proposition, or proof
term, compiled to a whitespace-flexible literal PCRE2 regular expression.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import shlex
import shutil
import subprocess
from collections import Counter
from pathlib import Path

WT = Path('/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-ball-exterior-boundary-sum-r6')
S = Path('/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo/.scratch/ball-exterior-boundary-sum-r6')
OUT = Path('/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo/.scratch/ball-exterior-boundary-sum-r6')
BASE = '66a97bea044698a243b69e14ccddb6eb0f52fe4e'
EXPECTED_HEAD = '0a42e562c6f458c644c0e61842e3a7853f954bce'
HAVE_RE = re.compile(r'(?<![A-Za-z0-9_])have(?![A-Za-z0-9_])')


def norm(text: str) -> str:
    return ' '.join(text.split())


def sha(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def mask_comments_and_strings(text: str) -> str:
    """Mask comments and string contents, preserving offsets and newlines."""
    out = list(text)
    i = 0
    block_depth = 0
    in_string = False
    while i < len(text):
        if block_depth:
            if text.startswith('/-', i):
                out[i] = out[i + 1] = ' '
                block_depth += 1
                i += 2
            elif text.startswith('-/', i):
                out[i] = out[i + 1] = ' '
                block_depth -= 1
                i += 2
            else:
                if text[i] != '\n':
                    out[i] = ' '
                i += 1
            continue
        if in_string:
            if text[i] == '\\' and i + 1 < len(text):
                if text[i] != '\n':
                    out[i] = ' '
                if text[i + 1] != '\n':
                    out[i + 1] = ' '
                i += 2
            elif text[i] == '"':
                in_string = False
                i += 1
            else:
                if text[i] != '\n':
                    out[i] = ' '
                i += 1
            continue
        if text.startswith('--', i):
            j = text.find('\n', i)
            if j < 0:
                j = len(text)
            for k in range(i, j):
                out[k] = ' '
            i = j
        elif text.startswith('/-', i):
            out[i] = out[i + 1] = ' '
            block_depth = 1
            i += 2
        elif text[i] == '"':
            in_string = True
            i += 1
        else:
            i += 1
    assert block_depth == 0 and not in_string
    return ''.join(out)


def line_offsets(text: str) -> list[int]:
    offsets = [0]
    offsets.extend(m.end() for m in re.finditer('\n', text))
    return offsets


def line_number(offsets: list[int], pos: int) -> int:
    import bisect
    return bisect.bisect_right(offsets, pos)


def body_position(text: str) -> int:
    candidates = []
    for pattern in [r':=\s*by\b', r':=\s*\(rfl\)', r':=\s*\n', r'\bwhere\s*\n']:
        m = re.search(pattern, text)
        if m:
            candidates.append(m.start())
    return min(candidates) if candidates else len(text)


def top_level_colon(masked: str, start: int = 0, stop: int | None = None) -> int | None:
    if stop is None:
        stop = len(masked)
    pairs = {')': '(', ']': '[', '}': '{', '⟩': '⟨'}
    stack: list[str] = []
    i = start
    while i < stop:
        c = masked[i]
        if c in '([{⟨':
            stack.append(c)
        elif c in pairs:
            if stack and stack[-1] == pairs[c]:
                stack.pop()
        elif c == ':' and not stack and not masked.startswith(':=', i):
            return i
        i += 1
    return None


def top_level_assign(masked: str, start: int = 0, stop: int | None = None) -> int | None:
    if stop is None:
        stop = len(masked)
    pairs = {')': '(', ']': '[', '}': '{', '⟩': '⟨'}
    stack: list[str] = []
    i = start
    while i < stop:
        c = masked[i]
        if c in '([{⟨':
            stack.append(c)
        elif c in pairs:
            if stack and stack[-1] == pairs[c]:
                stack.pop()
        elif not stack and masked.startswith(':=', i):
            return i
        i += 1
    return None


def have_block(masked: str, start: int, offsets: list[int]) -> int:
    """End of a tactic `have`, including its indented multiline proof."""
    ln = line_number(offsets, start)
    line_start = offsets[ln - 1]
    # Use the `have` token's own column, not just the line's leading spaces.
    # In `· have h : P := by`, tactics following the proof are indented to the
    # token column, while the inner `by` proof is indented further.
    indent = start - line_start
    end = len(masked)
    for next_ln in range(ln + 1, len(offsets) + 1):
        a = offsets[next_ln - 1]
        b = offsets[next_ln] if next_ln < len(offsets) else len(masked)
        line = masked[a:b]
        stripped = line.strip()
        if not stripped:
            continue
        next_indent = len(line) - len(line.lstrip(' '))
        if next_indent <= indent:
            end = a
            break
    return end


def safe_name(name: str) -> str:
    return re.sub(r'[^A-Za-z0-9_]+', '-', name).strip('-') or 'anonymous'


def extract() -> dict:
    head = subprocess.check_output(['git', '-C', str(WT), 'rev-parse', 'HEAD'], text=True).strip()
    assert head == EXPECTED_HEAD, head
    assert subprocess.check_output(['git', '-C', str(WT), 'status', '--porcelain'], text=True) == ''
    inv = json.loads((S / 'declaration-inventory.json').read_text())
    assert inv['head'] == head and inv['base'] == BASE
    declarations = []
    all_have_ids = []
    qualifying_have_ids = []
    goal_ids = []
    for idx, d in enumerate(inv['declarations'], 1):
        text = d['text']
        masked = mask_comments_and_strings(text)
        offsets = line_offsets(text)
        body = body_position(text)
        signature = text[:body].rstrip()
        sig_masked = masked[:body]
        colon = top_level_colon(sig_masked)
        goal = signature[colon + 1:].strip() if colon is not None else signature.strip()
        assert goal, (idx, d['name'])
        span = d['end'] - d['start'] + 1
        # Conservative interpretation of "more than about five lines": every
        # changed declaration spanning six or more lines is included, even a def.
        qualifying = span > 5
        did = f'd{idx:03d}'
        goal_id = f'{did}-goal'
        record = {
            'id': did,
            'declaration_index': idx,
            'file': d['file'],
            'name': d['name'],
            'kind': d['kind'],
            'visibility': 'private' if 'private' in d['modifiers'] else 'public',
            'start_line': d['start'],
            'end_line': d['end'],
            'span_lines': span,
            'proof_body_line_count': len(text[body:].splitlines()) if body < len(text) else 0,
            'qualifying': qualifying,
            'qualifying_rule': 'changed declaration span > 5 lines (conservative superset of proof-body threshold)',
            'statement': signature,
            'goal': goal,
            'goal_id': goal_id if qualifying else None,
            'haves': [],
        }
        if qualifying:
            goal_ids.append(goal_id)
        occurrences = list(HAVE_RE.finditer(masked))
        for seq, match in enumerate(occurrences, 1):
            start = match.start()
            end = have_block(masked, start, offsets)
            block = text[start:end].rstrip()
            block_masked = masked[start:end]
            assign = top_level_assign(block_masked, len('have'))
            assert assign is not None, (idx, d['name'], d['start'] + line_number(offsets, start) - 1, block)
            colon = top_level_colon(block_masked, len('have'), assign)
            header_stop = colon if colon is not None else assign
            header = block_masked[len('have'):header_stop].strip()
            name_match = re.match(r'([^\s:({\[]+)?(.*)\Z', header, re.S)
            assert name_match
            source_name = name_match.group(1)
            anonymous = not source_name
            name = source_name or 'this'
            binders = name_match.group(2).strip()
            proposition = block[colon + 1:assign].strip() if colon is not None else None
            proof_term = block[assign + 2:].strip()
            assert proof_term, (idx, name, block)
            line = d['start'] + line_number(offsets, start) - 1
            hid = f'{did}-have-{line}-{safe_name(name)}-{seq}'
            h = {
                'id': hid,
                'sequence_in_declaration': seq,
                'declaration_id': did,
                'declaration_index': idx,
                'declaration_name': d['name'],
                'file': d['file'],
                'line': line,
                'name': name,
                'source_name': source_name,
                'anonymous': anonymous,
                'binders': binders,
                'proposition': proposition,
                'proposition_status': 'explicit' if proposition is not None else 'inferred; no explicit type ascription',
                'proof_term': proof_term,
                'source': block,
                'qualifying': qualifying,
                'searched_item_ids': [],
            }
            record['haves'].append(h)
            all_have_ids.append(hid)
            if qualifying:
                qualifying_have_ids.append(hid)
        declarations.append(record)
    result = {
        'schema': 'subgoal-inventory-v1',
        'head': head,
        'base': BASE,
        'rule_30': 'For each proof of more than about five lines, search its goal and each have.',
        'coverage_rule': 'All changed declarations with total source span > 5 lines qualify; this conservatively includes definitions and proofs whose body alone might be shorter.',
        'changed_declarations': len(declarations),
        'qualifying_declarations': sum(d['qualifying'] for d in declarations),
        'all_source_have_occurrences': len(all_have_ids),
        'qualifying_have_occurrences': len(qualifying_have_ids),
        'all_have_ids': all_have_ids,
        'qualifying_have_ids': qualifying_have_ids,
        'goal_ids': goal_ids,
        'declarations': declarations,
    }
    (OUT / 'subgoal-inventory.json').write_text(json.dumps(result, indent=2, ensure_ascii=False) + '\n')
    return result


def make_items(inv: dict) -> list[dict]:
    items = []
    for d in inv['declarations']:
        if not d['qualifying']:
            continue
        items.append({
            'id': d['goal_id'], 'declaration_id': d['id'],
            'declaration_index': d['declaration_index'], 'declaration_name': d['name'],
            'file': d['file'], 'line': d['start_line'], 'have_id': None,
            'kind': 'declaration_goal', 'source_text': d['goal'],
            'query_text': norm(d['goal']), 'domain_query_ids': {},
        })
        for h in d['haves']:
            # Every have has its proof term searched. This is essential for
            # inferred haves and also covers explicit steps such as hvc's
            # injective_range application. Explicit propositions are searched
            # independently as well.
            specs = []
            if h['proposition'] is not None:
                specs.append(('have_proposition', h['proposition']))
            specs.append(('have_proof_term', h['proof_term']))
            for kind, source in specs:
                iid = f"{h['id']}-{'prop' if kind == 'have_proposition' else 'term'}"
                h['searched_item_ids'].append(iid)
                items.append({
                    'id': iid, 'declaration_id': d['id'],
                    'declaration_index': d['declaration_index'],
                    'declaration_name': d['name'], 'file': d['file'], 'line': h['line'],
                    'have_id': h['id'], 'have_name': h['name'], 'kind': kind,
                    'source_text': source, 'query_text': norm(source), 'domain_query_ids': {},
                })
    return items


def literal_whitespace_regex(text: str) -> str:
    chunks = re.split(r'\s+', text.strip())
    assert all(chunks)
    return r'\s+'.join(re.escape(chunk) for chunk in chunks)


def prepare_base(destination: Path) -> None:
    if destination.exists():
        shutil.rmtree(destination)
    destination.mkdir(parents=True)
    archive = subprocess.Popen(['git', '-C', str(WT), 'archive', BASE, 'TauCeti'], stdout=subprocess.PIPE)
    assert archive.stdout is not None
    extract = subprocess.run(['tar', '-x', '-C', str(destination)], stdin=archive.stdout)
    assert archive.wait() == 0
    assert extract.returncode == 0


def search(inv: dict) -> dict:
    items = make_items(inv)
    (OUT / 'subgoal-inventory.json').write_text(json.dumps(inv, indent=2, ensure_ascii=False) + '\n')
    scratch = OUT / '.scratch' / 'subgoal-exact-base'
    prepare_base(scratch)
    domains = {
        'mathlib': WT / '.lake/packages/mathlib/Mathlib',
        'current': WT / 'TauCeti',
        'base': scratch / 'TauCeti',
    }
    assert all(p.is_dir() for p in domains.values()), domains
    queries = []
    cache = {}
    log = [
        '# Exhaustive Rule-30 goal/have full-text searches\n\n',
        f'HEAD `{inv["head"]}`; exact base `{BASE}`.\n\n',
        'Every query is the complete whitespace-normalized source expression, not a fixed-vocabulary identifier. '
        'The PCRE2 expression escapes every literal character and replaces each source whitespace run by `\\s+`; '
        '`rg -U` therefore searches the full Lean source across line breaks. No result limit is applied. '
        '`hit_lines` counts output lines and `hits` contains the complete stdout.\n\n',
        'Domains: full pinned Mathlib, full current TauCeti, and a `git archive` of full exact-base TauCeti. '
        'Open-PR declaration-level statement searches remain in `open-pr-searches.log`; Rule 30 itself requires full-text Mathlib/Tau Ceti searches for goals and haves.\n\n',
        '## Item-to-query map\n\n',
    ]
    for number, item in enumerate(items, 1):
        pattern = literal_whitespace_regex(item['query_text'])
        log.append(f"### {item['id']}\n\n")
        log.append(f"{item['kind']}; `{item['file']}:{item['line']}`; declaration `{item['declaration_name']}`")
        if item['have_id']:
            log.append(f"; have `{item['have_name']}` (`{item['have_id']}`)")
        log.append(f"\n\nComplete normalized source expression:\n\n```lean\n{item['query_text']}\n```\n\n")
        for label, root in domains.items():
            key = (label, item['query_text'])
            if key not in cache:
                qid = f'q{len(queries) + 1:04d}-{label}'
                cmd = ['rg', '-n', '-U', '--pcre2', '--no-ignore', '--hidden', '-g', '*.lean',
                       '--color', 'never', '-e', pattern, str(root)]
                proc = subprocess.run(cmd, cwd=WT, text=True, stdout=subprocess.PIPE,
                                      stderr=subprocess.PIPE, timeout=120)
                assert proc.returncode in (0, 1), (qid, proc.returncode, proc.stderr, cmd)
                hits = proc.stdout.splitlines()
                query = {
                    'id': qid, 'domain': label, 'root': str(root),
                    'source_expression': item['query_text'], 'source_sha256': sha(item['query_text']),
                    'literal_whitespace_pcre2': pattern, 'command': cmd,
                    'command_shell': shlex.join(cmd), 'exit_code': proc.returncode,
                    'hit_lines': len(hits), 'hits': hits, 'stderr': proc.stderr,
                }
                queries.append(query)
                cache[key] = qid
                log.append(f"#### New {label} query `{qid}`\n\n```sh\n{shlex.join(cmd)}\n```\n\n")
                log.append(f"exit {proc.returncode}; hit lines {len(hits)}; complete hits:\n\n```text\n")
                log.extend(hit + '\n' for hit in hits)
                log.append('```\n\n')
            else:
                qid = cache[key]
                query = queries[int(qid.split('-')[0][1:]) - 1]
                log.append(f"#### Reused {label} query `{qid}`\n\n"
                           f"Identical complete expression and domain; original command, exit {query['exit_code']}, "
                           f"{query['hit_lines']} hit lines, and complete hits appear under `{qid}` below/above.\n\n")
            item['domain_query_ids'][label] = qid
        if number % 20 == 0:
            print(f'mapped/searched {number}/{len(items)} items; {len(queries)} unique domain queries', flush=True)
    result = {
        'schema': 'subgoal-searches-v1',
        'head': inv['head'], 'base': BASE,
        'query_method': 'complete whitespace-normalized source goal/proposition/proof term as a literal whitespace-flexible PCRE2 search; no vocabulary or hit cap',
        'domains': {k: str(v) for k, v in domains.items()},
        'item_count': len(items),
        'unique_domain_query_count': len(queries),
        'items': items,
        'queries': queries,
    }
    (OUT / 'subgoal-searches.json').write_text(json.dumps(result, indent=2, ensure_ascii=False) + '\n')
    (OUT / 'subgoal-searches.log').write_text(''.join(log))
    shutil.rmtree(scratch)
    return result


def validate(inv: dict | None = None, searches: dict | None = None) -> dict:
    if inv is None:
        inv = json.loads((OUT / 'subgoal-inventory.json').read_text())
    if searches is None:
        searches = json.loads((OUT / 'subgoal-searches.json').read_text())
    # Re-extraction independently reconciles every source have occurrence with
    # the saved inventory, preventing silent parser omissions.
    fresh = extract()
    assert fresh['all_have_ids'] == inv['all_have_ids']
    assert fresh['qualifying_have_ids'] == inv['qualifying_have_ids']
    assert fresh['goal_ids'] == inv['goal_ids']
    # Independent raw-token reconciliation against `git show HEAD:file`, not
    # merely against the saved declaration text. Every lexical source `have`
    # in a changed declaration must be represented by exactly one extracted ID.
    original_inv = json.loads((S / 'declaration-inventory.json').read_text())
    source_cache = {}
    raw_have_count = 0
    for original, extracted in zip(original_inv['declarations'], fresh['declarations']):
        filename = original['file']
        if filename not in source_cache:
            source_cache[filename] = subprocess.check_output(
                ['git', '-C', str(WT), 'show', f"{fresh['head']}:{filename}"], text=True).splitlines()
        actual_text = '\n'.join(source_cache[filename][original['start'] - 1:original['end']])
        assert actual_text == original['text'], (filename, original['name'])
        raw_count = len(HAVE_RE.findall(mask_comments_and_strings(actual_text)))
        assert raw_count == len(extracted['haves']), (filename, original['name'], raw_count)
        raw_have_count += raw_count
    assert raw_have_count == len(fresh['all_have_ids'])
    expected_items = make_items(fresh)
    (OUT / 'subgoal-inventory.json').write_text(json.dumps(fresh, indent=2, ensure_ascii=False) + '\n')
    expected_by_id = {x['id']: x for x in expected_items}
    actual_by_id = {x['id']: x for x in searches['items']}
    assert len(actual_by_id) == len(searches['items'])
    assert set(actual_by_id) == set(expected_by_id), (set(expected_by_id) - set(actual_by_id), set(actual_by_id) - set(expected_by_id))
    query_map = {q['id']: q for q in searches['queries']}
    assert len(query_map) == len(searches['queries'])
    for iid, expected in expected_by_id.items():
        actual = actual_by_id[iid]
        for field in ['declaration_id', 'have_id', 'kind', 'source_text', 'query_text']:
            assert actual[field] == expected[field], (iid, field)
        assert set(actual['domain_query_ids']) == {'mathlib', 'current', 'base'}, iid
        for domain, qid in actual['domain_query_ids'].items():
            q = query_map[qid]
            assert q['domain'] == domain
            assert q['source_expression'] == expected['query_text']
            assert q['source_sha256'] == sha(expected['query_text'])
            assert q['exit_code'] in (0, 1) and q['hit_lines'] == len(q['hits'])
            assert q['command'][q['command'].index('-e') + 1] == q['literal_whitespace_pcre2']
            assert q['literal_whitespace_pcre2'] == literal_whitespace_regex(expected['query_text'])
    searched_have_ids = {x['have_id'] for x in searches['items'] if x['have_id']}
    searched_goal_ids = {x['id'] for x in searches['items'] if x['kind'] == 'declaration_goal'}
    assert searched_have_ids == set(fresh['qualifying_have_ids'])
    assert searched_goal_ids == set(fresh['goal_ids'])
    # Explicit per-have proposition/proof-term coverage, including inferred ones.
    for d in fresh['declarations']:
        if not d['qualifying']:
            continue
        for h in d['haves']:
            related = [x for x in searches['items'] if x['have_id'] == h['id']]
            assert any(x['kind'] == 'have_proof_term' for x in related), h['id']
            assert any(x['kind'] == 'have_proposition' for x in related) == (h['proposition'] is not None), h['id']
    # Judge regressions must be visibly present with their decisive expressions.
    d28 = fresh['declarations'][27]
    assert d28['name'] == 'chartAt_homeomorph_of_mem_range_of_collarPiece'
    assert {h['name'] for h in d28['haves']} == {'hv0', 'hqv', 'hqr', 'hformula', 'hvc', 'hpmap', 'hqmap'}
    by_name = {h['name']: h for h in d28['haves']}
    assert by_name['hv0']['proposition'] is None and 'range_normal_eq_zero' in by_name['hv0']['proof_term']
    assert 'collarChart' in by_name['hformula']['proposition'] and 'collarDiffeomorph' in by_name['hformula']['proposition']
    assert 'injective_range' in by_name['hvc']['proof_term']
    d22 = fresh['declarations'][21]
    assert d22['name'] == 'boundarySumHomeomorph' and len(d22['haves']) == 9
    summary = {
        'status': 'PASS', 'head': fresh['head'], 'base': BASE,
        'changed_declarations': fresh['changed_declarations'],
        'qualifying_declarations': fresh['qualifying_declarations'],
        'all_source_have_occurrences_reconciled': len(fresh['all_have_ids']),
        'raw_head_source_have_tokens_independently_reconciled': raw_have_count,
        'qualifying_haves_searched': len(searched_have_ids),
        'qualifying_goals_searched': len(searched_goal_ids),
        'search_items_validated': len(searches['items']),
        'unique_domain_queries_validated': len(searches['queries']),
        'query_exit_code_counts': dict(Counter(q['exit_code'] for q in searches['queries'])),
        'queries_with_hits_by_domain': dict(Counter(q['domain'] for q in searches['queries'] if q['hit_lines'])),
        'unsearched_qualifying_goal_ids': sorted(set(fresh['goal_ids']) - searched_goal_ids),
        'unsearched_qualifying_have_ids': sorted(set(fresh['qualifying_have_ids']) - searched_have_ids),
        'regressions': {
            'entry_28_haves': list(by_name),
            'entry_22_have_count': len(d22['haves']),
        },
    }
    (OUT / 'subgoal-validation.json').write_text(json.dumps(summary, indent=2, ensure_ascii=False) + '\n')
    return summary


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('action', choices=['extract', 'search', 'validate', 'all'])
    args = parser.parse_args()
    if args.action in ('extract', 'all'):
        inv = extract()
        print(json.dumps({k: v for k, v in inv.items() if k in ['changed_declarations', 'qualifying_declarations', 'all_source_have_occurrences', 'qualifying_have_occurrences']}, indent=2))
    if args.action in ('search', 'all'):
        inv = json.loads((OUT / 'subgoal-inventory.json').read_text())
        result = search(inv)
        print('search items', result['item_count'], 'unique domain queries', result['unique_domain_query_count'])
    if args.action in ('validate', 'all'):
        summary = validate()
        print(json.dumps(summary, indent=2))


if __name__ == '__main__':
    main()
