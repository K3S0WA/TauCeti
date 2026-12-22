# AccessibleLimits §1.2.3 Direction A — first style rejection

Candidate `e47c7172f0c4be707f9bd8a59566788609e0ff6a` on `pr/equifier-presentable`, based on
`661545c04d8c764ecd85004da8a0da5f110e7a30`, adds only the 640-line
`TauCeti/CategoryTheory/Presentable/EquifierFactorization.lean`, SHA-256
`87d87dd6cff6792c09f53f74c7574b212b49c9a48398da1f1440faa64fb03a85`.

The final public statement matches the canonical target, including arbitrary infinite `lam < κ` and
only `F` preserving presentables. The explicit dense equalizing-chain construction is mathematically
coherent: presentable equalizing successors, filtered cocones at limits, global transfinite
compatibility, a κ-small presentable final colimit, preserved-`F` hom-ext, and the exact initial-map
factorization. Internal order instances on `equalizingChain` are derived by the final construction;
they are not extra assumptions of the roadmap theorem.

Independent checks on the exact committed bytes passed:

- warning-fatal copied-source elaboration and the **2,594-job** named build;
- the ordinary-import consumer exercising named fields, the existential corollary, and `equifier φ φ`;
- native LocalAxioms on **284 compiled declarations, zero violations**;
- one-file TauCeti-only scope, clean worktree, `git diff --check`, and 51 declarations with maximum
  raw declaration span **38 lines**.

The candidate is nevertheless **rejected**, because the actual TauCetiTools `long_lines.py` checker
fails on nine non-exempt lines:

| Line | Characters |
|---|---:|
| 184 | 109 |
| 222 | 104 |
| 228 | 104 |
| 240 | 102 |
| 372 | 106 |
| 427 | 114 |
| 536 | 120 |
| 539 | 146 |
| 543 | 101 |

TauCeti disables Mathlib's built-in `longLine` linter and runs this separate source checker, so the
successful named build and `--builtin-only` lint do not clear it. The exact output is
`al-1.2.3-a-first-long-lines.log`.

The verdict requested a formatting-only repair with unchanged declarations, hypotheses and proof
content, a fresh commit, and reruns of the focused build, consumer, line checker and source/Q5
checks. m1 continues once; Direction B remains accepted. This is a style rejection, not a
mathematical counterexample or acceptance. No full verifier, delivery selection or external CI is
claimed. Rejected at 2026-12-22T19:55:38Z.
