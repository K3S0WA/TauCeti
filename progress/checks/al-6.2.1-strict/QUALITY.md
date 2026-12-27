# Quality pass — AL §6.2.1 strict-pullback route

Quality pass:
- Q1 Mathlib duplicates: **checked** — pinned Mathlib already supplies inverse-image closure under
  cardinal-filtered colimits and `Equivalence.isAccessibleCategory`. The new work is the
  preimage/strict equivalence, its composite with the accepted strict/pseudo equivalence, and the
  accessibility/existential packaging. No existing closure or transport theorem is duplicated.
- Q2 Tau Ceti duplicates, on main and in open PRs: **checked** — current main
  `017645e1e702a05c75900a92601120c608b8fde3` has none of the new names and no
  `Presentable/InverseImageAccessible.lean`. Fresh exact open-PR searches for the principal
  equivalence and theorem returned zero. The base contains none of the new names.
- Q3 Hypotheses: **declined** for repleteness — the other accessible-embedding premise already
  implies it by `IsClosedUnderCardinalFilteredColimits.isClosedUnderIsomorphisms`, compiled in
  `Q3.lean`; it is retained as stated and supplies the isofibration. **declined** for accessibility
  of `K`, `M` and `P.FullSubcategory`, accessibility of `F`, and the existential closure premise:
  no counterexamples satisfying the other premises were established. These are the exact premises
  of the accepted pseudopullback theorem and the existing inverse-image closure construction, not
  hidden strengthenings. No necessity counterexample is claimed.
- Q4 Section variables: **checked** — ordinary `#check` signatures expose only the two independent
  categories/universes and the intended accessibility, repleteness and existential-embedding data.
  No chosen-cardinal, smallness or section-variable premise leaks. The `Type 0` consumer applies the
  final theorem to a genuine `PUnit` preimage object and infers actual `ℵ₀` closure.
- Q5 Proofs of at most 50 lines: **checked** — all nine declaration spans are at most **36**; source
  and consumer lines pass the 100-character check, and the new file has **192** lines. There are no
  anonymous examples, compatibility aliases, `sorry`, new axioms, `native_decide` or `set_option`.

The independent exact-head gate passed: **2,966 jobs**, source and consumer replays, 13 principal
and one Q3 standard-only reports, native **19/0**, and exact-base lint on **19 declarations** with
no findings. No full verifier, external CI or public GitHub action is claimed.
