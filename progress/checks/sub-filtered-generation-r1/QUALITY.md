# Quality pass — `pr/sub-filtered-generation-r1`

- **Exact head:** `914c58e61630d41f07d68eaf75a58c8928ee9a34`.
- **Original head:** `f17f4e93033edd4f1fb05e830f577d0acbcce119`.
- **Exact merged upstream base:** `017645e1e702a05c75900a92601120c608b8fde3`.
- **Merge commit:** `5740f4547e0e9596f4c9a7edcd71de6963c523b2`, with parents in the order
  original head, exact upstream base.
- **Roadmap label:** `Roadmap: ModelCategoryTheory`; prerequisite of ModelCategories §4.2.4 only.
- **Files / additions:** 127 lines in
  `TauCeti/CategoryTheory/ObjectProperty/FilteredGeneration.lean` and 210 in
  `TauCeti/CategoryTheory/Presentable/FilteredSubsetPresentation.lean`; **337 additions in two
  files**. `Presentable/FilteredClosure.lean` and everything from `ClosedSubset` onward are absent.
  No Consumer, Checks, Examples, or other PR files are included. The three original files remain
  byte-identical on `programme`.
- **Description.** Gives arbitrary colimit presentations a refinement by bounded `κ₁`-filtered
  subpresentations, assuming only `κ₁`-filtered colimits in the ambient category. Generalizes small
  filtered generation from `ℵ₀` to a regular `κ₁`, proves the unique public restricted-colimit
  presentability lemma, and obtains a presentable `cardinalInd` presentation and accessibility.
  The ordinary-import MC §4.2.4 consumer is checked at `κ₁ = ℵ₀`.

Quality pass:
- Q1 Mathlib duplicates: checked — exact-name searches found none of the new generator or principal
  theorem names in pinned Mathlib or upstream `017645e1…`. Mathlib has the related
  `Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT` construction, credited in the module doc,
  but for presentable stages in an accessible category; it does not provide this arbitrary-
  presentation version or the generation theorem (`final-duplicate-search.log`).
- Q2 Tau Ceti duplicates, on main and in open PRs: declined — none of the two files or principal
  declarations occurs on exact upstream main. Fresh lexical open-PR searches for
  `FilteredGeneration`, `HasSmallFilteredGenerator`, and `FilteredSubsetPresentation` each returned
  only TauCeti#71247, the original PR being repaired, with `incomplete_results=false`. This was not
  an exhaustive added-line scan of every open PR (`final-open-pr-search.log`).
- Q3 Hypotheses: declined — all small colimits were weakened to
  `[HasCardinalFilteredColimits C κ₁]`, all `ℵ₀` generation and closure premises were generalized
  to `κ₁`, and `le_cardinalInd_inf_of_le_ind` now assumes only `[LocallySmall C]` rather than
  ambient accessibility. The theorem-by-theorem audit follows. Regularity and partial-order
  instances are formation data for `IsCardinalFiltered`, `cardinalInd`, and the restricted-diagram
  API. No counterexample is claimed for those structures.
  - **`HasSmallFilteredGenerator` and `hasSmallFilteredGenerator_iff`.** The predicate requires only
    regular `κ₁`; it has no ambient accessibility, colimit-existence, or closure premise. Essential
    smallness, `P₀ ≤ P`, and `P ≤ P₀.cardinalInd κ₁` are its defining clauses, not hypotheses of
    the iff. The `ℵ₀` consumer converts from `ind` using `cardinalInd_aleph0` and the new iff.
  - **The restricted-colimit instance and the API lemmas `w`, `ι_map`, `hom_ext`, `ι_π`, `map_π`,
    `functor`, `cocone`, and `isColimit`.** `HasCardinalFilteredColimits C κ₁` is the actual
    existence requirement for the restricted colimits. Neither accessibility of `C` nor
    presentability of stages is assumed. `isColimit` needs no `SharplyLT` or filteredness of `J`;
    that additional hypothesis is used only later to make the refinement index `κ`-filtered. The
    private singleton/pair/`desc`/`fac` helpers add no independent mathematical premise.
  - **`isCardinalPresentable_colimit`.** `LocallySmall C` is needed to state and apply the canonical
    presentability theorem at universe `w`; `HasCardinalFilteredColimits C κ₁` forms the restricted
    colimit. Ambient accessibility was not added. For the stage-presentability premise, use the
    ordered category `ω₁ + 2`, regular `κ₁ = ℵ₀` and `κ = ℵ₁`, and a constant singleton
    presentation of `ω₁`. The restricted subset is a singleton, all other formation and colimit
    premises hold, but `ω₁` is not `ℵ₁`-presentable, so the conclusion fails without stage
    presentability. This avoids the earlier invalid use of `ω` at an uncountable cardinal.
  - **`le_cardinalInd_inf_of_le_ind`.** The three genuine counterexamples below use
    `C = ω₁ + 2`, `κ₁ = ℵ₀`, and `κ = ℵ₁`; `C` is complete and accessible, and
    `SharplyLT ℵ₀ ℵ₁` holds. In each, every premise other than the one being removed holds.
    * Dropping `hP₀ : P₀ ≤ P`: take `P = {ω₁}` and let `P₀` consist of all proper initial
      ordinals. These are `ℵ₁`-presentable and their ordinary filtered supremum is `ω₁`; `P` is
      closed because a filtered diagram with only stage `ω₁` has colimit `ω₁`. The presentable
      part of `P` is empty, so the claimed presentation fails.
    * Dropping `hgen : P ≤ P₀.cardinalInd κ₁`: take `P = {0, ω₁}` and `P₀ = {0}`. Containment,
      closure of `P`, and presentability of `P₀` hold, but the bottom object cannot generate `ω₁`.
      Again the claimed presentation fails.
    * Dropping `hpres : P₀ ≤ isCardinalPresentable C κ`: take `P = P₀ = {ω₁}`. Containment,
      singleton generation, and closure hold, but `ω₁` is not `ℵ₁`-presentable, so the presentable
      part and the claimed presentation are empty.
    * **Filtered closure of `P`: declined.** The proof uses it to put every restricted colimit in
      `P`. The set counterexample below proves necessity for the stronger equality in
      `exists_cardinalInd_eq_of_hasSmallFilteredGenerator`, but I did not establish an inclusion
      counterexample satisfying `hP₀`, `hgen`, `hpres`, and `hκ`; none is asserted here.
    * **`hκ : SharplyLT κ₁ κ`: declined.** It is used through
      `IsCardinalFilteredAndHasCardinalLT.isCardinalFiltered_subtype` to obtain a `κ`-filtered
      refinement index. No counterexample satisfying all other premises was established.
    * **Filtered colimits in `C`: declined.** They form the restricted colimits; no independent
      counterexample satisfying the other premises was established. Local smallness is statement
      and canonical-API data, not an accessibility assumption.
  - **`exists_cardinalInd_eq_of_hasSmallFilteredGenerator`.** Ambient accessibility is used to
    choose `κC`, enlarge it with `SharplyLT.exists_of_triple`, and apply the `cardinalInd`
    accessibility API. Its independent necessity is **declined**: no nonaccessible `C` satisfying
    the remaining generation and closure premises and refuting the equality was constructed.
    Filtered-colimit existence is likewise **declined**, as is essential smallness of `P₀`, which
    supplies the uniform cardinal through `le_isCardinalPresentable`. A proper-class family in
    `Type` does not by itself refute the final equality and is therefore not offered as a
    counterexample.
    * **Filtered closure has a genuine counterexample.** In `Type`, let `P` consist of all finite
      sets and all sets whose cardinality is an infinite successor cardinal, and let `P₀` consist
      of the finite sets. `P₀` is essentially small and contained in `P`; every object of `P` is an
      ordinary filtered colimit of its finite subsets. For every regular `κ`, the chain indexed by
      the ordinal `κ` with stages of cardinalities `ℵ_{α+1}`, `α < κ`, is `κ`-filtered. Its stages
      belong to `P`, but its union has cardinality `ℵ_κ`, a limit cardinal outside `P`. If the
      conclusion held at `κ`, the canonical closure theorem for `Q.cardinalInd κ` with
      `Q ≤ isCardinalPresentable C κ` would force this union back into `P`, a contradiction. All
      other hypotheses, including accessibility and all filtered colimits of `Type`, hold.
  - **`isAccessibleCategory_of_hasSmallFilteredGenerator`.** No new premise occurs beyond the
    previous theorem. Accessibility of `C`, filtered-colimit existence, and essential smallness
    retain the same declined audit. The preceding set example refutes the stronger `cardinalInd`
    equality, not bare accessibility of `P.FullSubcategory`; closure for this final corollary is
    therefore **declined**, with no direct bare-accessibility counterexample claimed.
- Q4 Section variables: checked — the exact-base unused-section/argument lint and both final
  warning-fatal source replays pass. The `omit` clauses remain where `κ₂`-regularity is unused.
- Q5 Proofs of at most 50 lines: checked — the conservative declaration-span audit checked 26
  declarations and reported maximum span 35 (`final-spans.log`).

## Exact-head verification

On clean committed head `914c58e61630d41f07d68eaf75a58c8928ee9a34`:

- named two-module `lake build --wfail`: **2,772 jobs, pass**;
- both exact-source `-DwarningAsError=true` replays: **pass**;
- exact-base scoped lint against `017645e1…`: **55 declarations, 13 environment linters, no
  findings**;
- native LocalAxioms: **59 declarations, zero violations**;
- external six-module programme overlay, generalized ordinary-import API consumer, and external
  MC §4.2.4/`LeftProperSmith` consumer at `κ₁ = ℵ₀`: **all warning-fatal builds pass**;
- eight principal `#print axioms` reports: only `propext`, `Classical.choice`, and `Quot.sound`;
- actual long-line checker: **pass**; declaration spans: **maximum 35**;
- PR scope: **337 additions, two files, 127 and 210 lines**, with no forbidden constructs;
- every build/replay started with at least 15 GiB free (lowest recorded reading about 18.8 GiB),
  sequentially in the pinned worktree with absolute paths and `TMPDIR=repo/.scratch`.

No full verifier, external CI, push, PR action, issue action, comment, Reedy work, MC §4.2.3 work,
collar/gluing work, or second ball repair was performed. Coordinator verification, submission
records, and safety-bundle refresh remain for the coordinator before that separate repair.
