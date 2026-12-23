# 2026-12-23 steering update verification

Source: Claude's `NOTES.md` on fork branch `claude-notes`, commit
`b766256dea51dfbe0e1571c15ddbacc12fb176f4` (`docs: notes of 2026-12-23`). The note explicitly
requires **no `pr/` branch changes**.

## Applied changes

- AL §3.2.1 uses the existing `CategoryTheory.Functor.IsIsofibration` in
  `TauCeti/CategoryTheory/FiberedCategory/Isofibration.lean`, with identity, composite, opposite,
  product and fibration instances. Only isomorphisms of categories, base changes, replete full
  subcategories, `Inserter.proj`, categorical-pullback projections, and §5.1 forgetful functors
  remain to prove.
- WFS §1.1.1, §1.1.3, §1.2.1, §2.1.1 and §2.1.2 are taken by others. Local proofs remain for local
  use only; prepare no submission branches and replace them with upstream when the relevant PR
  merges. #66097 supersedes #59133 for dependent results.
- GT1.5.01 is parked, not proved. Both limitation results are retained. A later restatement uses
  smooth tubular neighbourhoods with endpoint law `H 1 = g ∘ Φ` on the common domain; the earlier
  `Φ ∘ H 1 = g` formulation is a misprint and does not typecheck. ModelCategories rows take priority.
- #7256 also covers AL §1.2.3–1.2.5, §2.1.4–2.1.5, §3.1.1, §3.1.2, §3.2.1, §3.2.2, §4.1.1,
  WFS §5.2.1 and MC §3.3.1.
- `smxzdoppv` continues unchanged. After it ends, the next ready row is MC §1.2.1, not an
  AccessibleLimits or geometric-topology row.

## Primary-source checks

Public GitHub API responses are saved beside this file.

| PR | State and current title | Current head |
|---|---|---|
| #66090 | open — `feat: containment criterion for generated classes of morphisms` | `8dacd66bc14f77b840911d4d2e4db3389dce058d` |
| #66093 | open — `feat: induced weak factorization systems and their uniqueness` | `9a147bb83763e5e75c533ab8c793d7b2fc5e2b1e` |
| #66095 | open — `feat: pushout-products of saturated classes of morphisms` | `5249d8c40946cf4be7f7f79af3cae57454f16f3f` |
| #66097 | open — `feat: small object argument in locally presentable categories` | `e43f8f1196906eca26b941c79cde9af2bd35aeda` |

Issue #7256 is open with title
`[Intention]: ModelCategoryTheory — Quillen adjunctions, Smith's theorem, accessible weak factorization systems, equifiers and inserters, derived functors (Layer 1)`.
Its current body contains every target label listed above (`1.2.3`, `1.2.4`, `1.2.5`, `2.1.4`,
`2.1.5`, `3.1.1`, `3.1.2`, `3.2.1`, `3.2.2`, `4.1.1`, `5.2.1`, `3.3.1`). These are ownership
confirmations, not CI, review, merge, or publication claims.
