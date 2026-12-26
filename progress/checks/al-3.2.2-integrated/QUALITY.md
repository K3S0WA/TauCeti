# Quality pass — integrated AL §3.2.2

Quality pass:
- Q1 Mathlib duplicates: **checked** — pinned Mathlib has no `StrictCategoricalPullback` or these
  comparison/equivalence declarations. The implementation reuses `CategoricalPullback`, `Hom.w`,
  `mkIso`, `IsHomLift`, `Functor.IsEquivalence` and `asEquivalence`, not a parallel carrier.
- Q2 Tau Ceti duplicates, on main and in open PRs: **checked** — main has no comparison or
  equivalence. Exact open-PR searches for the principal new names returned zero. The broader
  `StrictCategoricalPullback` search found #71735, whose inspected patch adds `mkIso` and base
  change but no comparison/equivalence. Supplier #67569 and #70400 were not changed.
- Q3 Hypotheses: **checked** — only essential surjectivity and its equivalence consequences use
  `[P.IsIsofibration]`. The two distinct inclusions into `Codiscrete (Fin 2)` have empty strict
  pullback, inhabited pseudopullback, no isofibration for the second inclusion, and no essential
  surjectivity. Full, faithful and projection declarations need no isofibration. No other logical
  premise was added.
- Q4 Section variables: **checked** — all three unrelated category universes remain. Consumers
  instantiate `Type 1`, `Cat`, `Discrete Unit` and `Codiscrete (Fin 2)`; no section object or
  isofibration leaked into the arbitrary-`P` declarations.
- Q5 Proofs of at most 50 lines: **checked** — actual declaration spans are at most **34**. All
  source and consumer lines are at most 100 characters; the canonical file has 342 lines.

Both direction gates and the final integrated gate pass: **2,168 jobs**, source replay, both
ordinary consumers, sixteen standard-only principal reports, native **101/0**, and exact-base
lint on **101 declarations** with no findings. No full verifier, external CI or public GitHub
action is claimed.
