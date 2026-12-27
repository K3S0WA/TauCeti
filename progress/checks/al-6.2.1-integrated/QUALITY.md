# Quality pass — integrated AL §6.2.1

Quality pass:
- Q1 Mathlib duplicates: **checked** — pinned Mathlib supplies the inverse-image filtered-colimit
  closure instance and `Equivalence.isAccessibleCategory`, both consumed. The direct
  pseudopullback equivalence and its accessibility consequences are genuinely new. No duplicate
  closure instance, compatibility wrapper or parallel category is introduced.
- Q2 Tau Ceti duplicates, on main and in open PRs: **checked** — current main
  `017645e1e702a05c75900a92601120c608b8fde3` has none of the new names and no
  `Presentable/AccessiblePreimage.lean`. Fresh exact open-PR searches for the equivalence and both
  existential theorem forms returned zero. The strict alternative is separately recorded and not
  integrated as a duplicate.
- Q3 Hypotheses: **checked** for repleteness in the equivalence — the two-object indiscrete example
  has an empty inverse image but a nonempty categorical pullback, so no equivalence exists without
  repleteness. For the full accessibility theorem, **declined** a repleteness counterexample
  satisfying all other premises because existential filtered-colimit closure already implies
  repleteness; it remains explicit for the roadmap and direct equivalence. **declined** for
  accessibility of `K`, `M` and `P.FullSubcategory`, accessibility of `F`, and the existential
  closure premise: no genuine counterexamples satisfying the other premises were established.
  The closure-only theorem has no repleteness or ambient-accessibility premises to audit.
- Q4 Section variables: **checked** — public signatures have independent `w`, `v₁`, `v₂`, `u₁`,
  `u₂`, no residual cardinal or smallness premise, and no section-variable leakage. The ordinary
  `Type 0` consumer applies both final theorems and their conjunction to a genuine `PUnit` object
  and infers actual `ℵ₀` closure.
- Q5 Proofs of at most 50 lines: **checked** — all nine declaration spans are at most **27**;
  source and consumer lines pass the 100-character check, and the only new file has **189** lines.
  There are no anonymous examples, `sorry`, new axioms, `native_decide` or `set_option`.

Both the independent candidate gate and the integrated-ref gate passed: **2,884 jobs**, exact
source and consumer replays, 9 principal + 4 Q3 standard-only reports, native **25/0**, and
exact-base lint on **25 declarations** with no findings. No full verifier, external CI or public
GitHub action is claimed.
