# WFS 5.1.4 delivery plan under the proof-size limits

Updated: 2026-12-19 after the proof-planning rule was added to `progress/RULES.md`.

This is a planning record, not evidence that reconstruction is implemented or statement checked. The
current run `smxudbpjw` is still working, with no accepted report.

## Why the split must be planned now

The already independently replayed support fragments contain 1,355 lines: 337 forward EM comparison,
77 forward adjunctions, 249 vertical-arrow/square category, 341 codomain normalization and 351
source-connectedness normalization. The actual Prop4 reconstruction still needs the transported
vertical composition, factorization/comultiplication, distributive-law proof and double-category
comparison. It could therefore exceed one 3,000-line pull request before integration cleanup.

## Independent contribution boundaries

Plan the two mathematical halves independently:

- **algebra/right-map recognition:** total-arrow EM comparison, the codomain normalization actually
  used, vertical-composition transport, the constructed AWFS, and its algebra comparison.
- **coalgebra/left-map recognition:** the dual source-connected normalization, coalgebra
  reconstruction, constructed AWFS, and its coalgebra comparison.

Each final pull request must be based on upstream, contain only `TauCeti/` changes, add at most 3,000
lines and have no new file over 1,250 lines. Neither half may import a module supplied only by the
other unmerged branch or by an unmerged helper pull request. The current algebra and coalgebra member
work is proof exploration, not an approved import graph or packaging plan.

A self-contained support contribution may be prepared separately if it has a genuine public API and
ordinary downstream witnesses, but recognition work that needs it must wait until that support is on
upstream before being based on it. No unmerged stacked dependency is acceptable. Alternatively, if
this fits the line caps, each independent recognition contribution must include the precise needed
support bytes rather than reference an unlisted external worktree. Any duplicated support in separate
self-contained candidates must be exact, justified and removed by the normal base-to-head diff once
one such source has landed upstream; no silent loss of an interface is allowed.

Inside either contribution, keep separate module boundaries for the input double-category data,
monad normalization/comparison, factorization/comultiplication, distributive-law equations and the
final double-category comparison. If a module would exceed 1,250 lines, split it at one of those
mathematical boundaries within the same independent contribution, not into a dependent second pull
request. If the entire planned contribution exceeds 3,000 additions, split only at a genuine
independent support/reconstruction or algebra/coalgebra boundary. Do not delete required laws,
checks, statements or examples merely to fit the cap, and do not replace the exact roadmap statement
with a smaller helper theorem.

## Gates while proving

After each meaningful addition and before every coordinator acceptance or integration, compute the
actual file lengths and the full upstream-to-candidate added-line count, including all necessary
unmerged support modules. Do not estimate these from prior fragments or from one staged batch. Check
the `TauCeti/`-only scope and transitivity of every import. A focused proof passing in `.scratch/`
does not waive any limit, and generated build products are never included.

The final independently run PR-shaped verifier must see exactly those committed `TauCeti/` changes,
not a mixed programme/research tree. Programme records remain separate. A receipt never establishes
external CI, approval, merge status or compatibility with another unmerged pull request.
