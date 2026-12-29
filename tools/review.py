#!/usr/bin/env python3
"""review.py <commit> [base]: leads for the review before a push (REVIEW-RULES.md, points 28 to 31). Reads git only, builds nothing, about 20 seconds.
It lists candidates, not faults, and what it does not name can still be wrong.
Environment: TC_REPO (Tau Ceti clone), TC_MAIN (its main, default upstream/main), ML_REPO (Mathlib, e.g. .lake/packages/mathlib), ML_REV (e.g. HEAD)."""
import subprocess as sp, sys, os, re, collections as C
H = os.path.dirname(os.path.abspath(__file__)); E = os.environ.get
R = E('TC_REPO', H + '/repo'); ML = E('ML_REPO', H + '/mathlib-src'); PIN = E('ML_REV', 'pin'); MAIN = E('TC_MAIN', 'upstream/main')
g = lambda *a, r=R: sp.run(['git', '-C', r, *a], capture_output=True, text=True).stdout
ref = sys.argv[1]; base = g('merge-base', sys.argv[2] if len(sys.argv) > 2 else MAIN, ref).strip()
KIND = r'theorem|lemma|def|abbrev|structure|class|instance|inductive'
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?((?:(?:public|private|protected|noncomputable|scoped|local)\s+)*)(' + KIND + r')\b\s*([^\s:({\[]*)')
files = [l.split('\t') for l in g('diff', '--name-status', '--no-renames', base, ref).splitlines()]
files = [(s, p) for s, p in files if s != 'D' and p.endswith('.lean')]
src = {p: g('show', f'{ref}:{p}').split('\n') for _, p in files}
def added(p):
    s = set(); n = 0
    for l in g('diff', '-U0', base, ref, '--', p).splitlines():
        m = re.match(r'@@ -\S+ \+(\d+)', l)
        if m: n = int(m[1]); continue
        if l.startswith('+') and not l.startswith('+++'): s.add(n); n += 1
    return s
new = {p: added(p) for p in src}
decls = []   # path, first line, last line, modifiers, kind, name, has docstring
for p, L in src.items():
    idx = [i for i, l in enumerate(L, 1) if DECL.match(l)]
    for k, i in enumerate(idx):
        end = i
        for j in range(i, len(L)):          # up to the next blank line at top level
            if j + 1 > i and L[j] and not L[j].startswith((' ', '\t')) and j + 1 != i: break
            end = j + 1
        while end > i and not L[end - 1].strip(): end -= 1
        m = DECL.match(L[i - 1]); j = i - 2
        while j >= 0 and re.match(r'(@\[|omit |open .* in$|--|  )', L[j]): j -= 1
        decls.append((p, i, end, m[1], m[2], m[3], j >= 0 and L[j].rstrip().endswith('-/')))
D = [d for d in decls if d[1] in new[d[0]]]
sec = lambda t: print(f'\n## {t}')
sh = lambda p: p.replace('TauCeti/', '', 1)

sec('Files')
for s, p in files: print(s, sh(p), len(src[p]), 'lines;', sum(d[0] == p and 'private' not in d[3] for d in D), 'new public,', sum(d[0] == p and 'private' in d[3] for d in D), 'private')

sec('Imports: no name declared in the module occurs in the file (unused, or needed only for instances, notation, what it re-exports)')
def modtext(m):
    f = m.replace('.', '/') + '.lean'
    return g('show', f'{ref}:{f}') if m.startswith('TauCeti') else g('show', f'{PIN}:{f}', r=ML)
for p, L in src.items():
    body = '\n'.join(l for l in L if not re.match(r'(public )?(meta )?import ', l)); words = set(re.findall(r"[\w'!?₀-₉]+", body))
    for l in L:
        m = re.match(r'(?:public )?(?:meta )?import (?:all )?(\S+)', l)
        if not m or not m[1].startswith(('TauCeti', 'Mathlib')): continue
        t = modtext(m[1])
        if not t: print(sh(p), m[1], 'NOT FOUND'); continue
        names = {x[2].split('.')[-1] for x in DECL.findall(re.sub(r'^', '', t, flags=re.M)) if x[2]} | {DECL.match(y)[3].split('.')[-1] for y in t.split('\n') if DECL.match(y)}
        if not (names & words): print(sh(p), '->', m[1], '(re-exports)' if 'public import' in t else '')

sec('Names: the last component is declared elsewhere (duplicate? or the same fact for another object?)')
short = C.Counter(d[5].split('.')[-1] for d in D if d[5]); pat = [n for n in short if len(n) > 6]
for r, rv, path in ((R, base, 'TauCeti'), (ML, PIN, 'Mathlib')):
    if not pat: break
    out = g('grep', '-n', '-E', r"(theorem|lemma|def|abbrev|instance) ([A-Za-z_.'₀-₉]*\.)?(" + '|'.join(re.escape(n) for n in pat) + r")([ :({\[]|$)", rv, '--', path, r=r)
    hit = C.defaultdict(list)
    for l in out.splitlines(): hit[re.search(r'(?:theorem|lemma|def|abbrev|instance) (?:[^\s:({\[]*\.)?([^\s.:({\[]+)', l)[1]].append(l.split(':', 1)[1][:170])
    for n, v in hit.items():
        print('\n'.join(v) if len(v) <= 6 else f'{path}: {n}, {len(v)} times, a common word')

sec('Public declarations without docstring')
for d in D:
    if 'private' not in d[3] and not d[6] and d[5]: print(sh(d[0]), d[1], d[4], d[5])

sec('Public declarations that nothing else on the branch uses (main result? or should it be private or go?)')
alltext = {p: '\n'.join(l for l in L) for p, L in src.items()}
for d in D:
    n = d[5].split('.')[-1]
    if not n or 'private' in d[3] or d[4] == 'instance': continue
    if sum(len(re.findall(r"(?<![\w'])" + re.escape(n) + r"(?![\w'])", re.sub(r'/-.*?-/', '', t, flags=re.S))) for t in alltext.values()) <= 1: print(sh(d[0]), d[1], d[4], d[5])

sec('Public declarations used in their own file only')
for d in D:
    n = d[5].split('.')[-1]
    if not n or 'private' in d[3] or d[4] == 'instance': continue
    k = {p for p, t in alltext.items() if re.search(r"(?<![\w'])" + re.escape(n) + r"(?![\w'])", t)}
    if k == {d[0]} and len(re.findall(r"(?<![\w'])" + re.escape(n) + r"(?![\w'])", re.sub(r'/-.*?-/', '', alltext[d[0]], flags=re.S))) > 1: print(sh(d[0]), d[1], d[4], d[5])

sec('Private declarations: does the statement mention anything of this file? If not, it is general: public, in its own place')
for d in D:
    if 'private' in d[3]: print(sh(d[0]), d[1], d[4], d[5])

sec('Possible silent unfolding, without a comment on the line before')
U = re.compile(r'(\bchange\b|\bshow\b|\brfl\b|:= rfl|\bfrom rfl\b|\binferInstanceAs\b|\bexact (h\w*|[a-z]) _*$|\bunfold\b|\berw\b)')
for p, L in src.items():
    for i, l in enumerate(L, 1):
        if i in new[p] and U.search(l) and not re.search(r'\(rfl\)|⟨rfl|rfl⟩|rintro|rcases|obtain|\| rfl', l) and not l.strip().startswith(('--', '/-')) and not L[i - 2].strip().startswith('--'): print(f'{sh(p)}:{i}: {l.strip()[:120]}')

sec('Exposed bodies')
for p, L in src.items():
    for i, l in enumerate(L, 1):
        if i in new[p] and '@[expose]' in l: print(f'{sh(p)}:{i}: {(l + " " + L[i])[:140]}')

sec('Long proofs (over 50) and long steps (a have or let over 10 lines: a lemma of its own?)')
for d in D:
    if d[2] - d[1] + 1 > 50: print(sh(d[0]), d[1], d[5], d[2] - d[1] + 1, 'lines')
    L = src[d[0]]; i = d[1]
    while i < d[2]:
        l = L[i]; m = re.match(r'( +)(have|let|suffices)\b', l)
        if m:
            j = i + 1
            while j < d[2] and (not L[j].strip() or len(L[j]) - len(L[j].lstrip()) > len(m[1])): j += 1
            if j - i > 10: print(f'{sh(d[0])}:{i + 1}: {l.strip()[:90]} ({j - i} lines)')
        i += 1

sec('Repeated blocks of 4 lines or more')
seen = C.defaultdict(list)
for p, L in src.items():
    T = [re.sub(r'\s+', ' ', l).strip() for l in L]
    for i in range(len(T) - 4):
        b = T[i:i + 4]
        if all(len(x) > 12 for x in b) and not b[0].startswith(('--', '/-', '*', 'import', 'public import')): seen['\n'.join(b)].append((p, i + 1))
last = None
for b, w in seen.items():
    if len(w) > 1 and any(i in new[p] for p, i in w):
        if last and all((p, i - 1) in last for p, i in w): last = w; continue
        print(' = '.join(f'{sh(p)}:{i}' for p, i in w[:5]), '|', b.split('\n')[0][:90]); last = w

sec('Words in comments')
for p, L in src.items():
    for i, l in enumerate(L, 1):
        if i in new[p] and re.search(r'\b(upstream|roadmap|this PR|TODO|Layer \d|target|milestone|consumer|coordinator|obviously|clearly)\b', l, re.I) and (l.strip().startswith(('--', '/-', '*')) or not re.search(r':=|\bby\b|\.target', l)): print(f'{sh(p)}:{i}: {l.strip()[:120]}')
