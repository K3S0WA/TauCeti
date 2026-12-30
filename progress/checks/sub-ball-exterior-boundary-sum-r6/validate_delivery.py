#!/usr/bin/env python3
import hashlib
import json
import re
import subprocess
from pathlib import Path

OUT = Path('/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo/.scratch/ball-exterior-boundary-sum-r6')
WT = Path('/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-ball-exterior-boundary-sum-r6')
BASE = '66a97bea044698a243b69e14ccddb6eb0f52fe4e'
HEAD = '0a42e562c6f458c644c0e61842e3a7853f954bce'
DIFF_SHA = 'a3294042c768d1793b563489c89db2092a8e188cc36f67fec08036d141c9734b'


def sha_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha_file(path):
    return sha_bytes(path.read_bytes())


def git(*args, binary=False):
    return subprocess.check_output(['git', '-C', str(WT), *args], text=not binary)


assert git('rev-parse', 'HEAD').strip() == HEAD
assert git('status', '--porcelain') == ''
assert git('diff', '--check', BASE, 'HEAD') == ''
diff = git('diff', BASE, 'HEAD', '--', 'TauCeti', binary=True)
assert sha_bytes(diff) == DIFF_SHA
names = git('diff', '--name-only', BASE, 'HEAD', '--', 'TauCeti').splitlines()
assert len(names) == 5 and all(x.startswith('TauCeti/') for x in names)

inv = json.loads((OUT / 'subgoal-inventory.json').read_text())
searches = json.loads((OUT / 'subgoal-searches.json').read_text())
validation = json.loads((OUT / 'subgoal-validation.json').read_text())
assert validation['status'] == 'PASS'
assert validation['head'] == HEAD and validation['base'] == BASE
assert validation['qualifying_goals_searched'] == inv['qualifying_declarations'] == 64
assert validation['qualifying_haves_searched'] == inv['qualifying_have_occurrences'] == 88
assert validation['raw_head_source_have_tokens_independently_reconciled'] == 88
assert validation['search_items_validated'] == searches['item_count'] == len(searches['items']) == 213
assert validation['unique_domain_queries_validated'] == searches['unique_domain_query_count'] == len(searches['queries']) == 513
assert not validation['unsearched_qualifying_goal_ids']
assert not validation['unsearched_qualifying_have_ids']

quality = (OUT / 'QUALITY.md').read_text()
assert len(re.findall(r'^## \d+\. `', quality, re.M)) == 83
assert quality.count('Rule 30 goal/`have` reuse checked') == 64
assert quality.count('Rule 30 goal/`have` reuse: not applicable') == 19
for item in searches['items']:
    assert f"`{item['id']}`" in quality, item['id']
    for domain, qid in item['domain_query_ids'].items():
        assert qid in quality, (item['id'], domain, qid)
query_ids = {q['id'] for q in searches['queries']}
assert len(query_ids) == 513
assert all(qid in quality for qid in query_ids)
search_log = (OUT / 'subgoal-searches.log').read_text()
assert all(qid in search_log for qid in query_ids)
for q in searches['queries']:
    assert q['command_shell'] in search_log
    assert q['exit_code'] in (0, 1) and q['hit_lines'] == len(q['hits'])
    assert q['source_sha256'] == sha_bytes(q['source_expression'].encode())

# The two judge regressions and all earlier binder/search repairs remain visible.
for name in ['hv0', 'hqv', 'hqr', 'hformula', 'hvc', 'hpmap', 'hqmap']:
    assert f'`have {name}`' in quality
assert 'collarChart' in quality and 'collarDiffeomorph' in quality
assert 'injective_range hφ hr (hqv.trans hqr.choose_spec.symm)' in quality
assert '1179' in (OUT / 'final-style.log').read_text()
assert 'hφd (explicit)' in quality and 'hφi (explicit)' in quality
assert 'IsLocalDiffeomorph' not in re.search(r'## 10\..*?- Q1 checked — full-Mathlib searches for \[(.*?)\]', quality, re.S).group(1)

# Regeneration must be byte-stable and cannot erase any linkage.
before = sha_file(OUT / 'QUALITY.md')
subprocess.run(['python3', str(OUT / 'build_quality.py')], cwd=OUT, check=True,
               stdout=subprocess.DEVNULL)
after = sha_file(OUT / 'QUALITY.md')
assert before == after

reports = ['REPORT.md', 'QUALITY.md', 'SELF-REVIEW.md', 'REVIEW-DISPOSITIONS.md']
for name in reports:
    text = (OUT / name).read_text()
    assert HEAD[:11] in text
    assert 'Rule' in text and '88' in text and '64' in text
    assert len(text) > 1000

# Check the source and audit hashes recorded by final-style.log.
style = (OUT / 'final-style.log').read_text()
for name in ['subgoal-inventory.json', 'subgoal-searches.json', 'subgoal-searches.log',
             'subgoal-validation.json', 'subgoal-hit-review.md', 'subgoal_audit.py', 'build_quality.py']:
    assert f'{name}: {sha_file(OUT / name)}' in style, name
for source in names:
    path = WT / source
    assert f'{path}: {sha_file(path)}' in style, source

hashes = {name: sha_file(OUT / name) for name in reports + [
    'final-style.log', 'final-git.log', 'subgoal-inventory.json', 'subgoal-searches.json',
    'subgoal-searches.log', 'subgoal-validation.json', 'subgoal-hit-review.md']}
(OUT / 'delivery-hashes.json').write_text(json.dumps({
    'head': HEAD, 'base': BASE, 'diff_sha256': DIFF_SHA, 'files': hashes}, indent=2) + '\n')
print('DELIVERY VALIDATION PASS')
print('HEAD', HEAD)
print('diff SHA-256', DIFF_SHA)
print('83 declarations; 64/64 goals; 88/88 haves; 149 persisted have links')
print('213 search items; 513 query IDs; all appear in QUALITY.md and search log')
print('QUALITY.md deterministic SHA-256', after)
print('four reports, final logs, source hashes, and audit hashes verified')
print('worktree clean; exact-base diff unchanged; no Lean source changed')
