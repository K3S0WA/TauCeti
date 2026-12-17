# ModelCategories §2.1.2 — Direction B (slice forms)

## Scope and outcome

**Direction B is complete.** This is not a claim that all of MC §2.1.2 is complete: Direction A
(identities, composites, and opposites) belongs to m1. No derived-adjunction result (§2.1.3) is
included.

`QuillenSlices.lean` proves the following public results, without `sorry`, new axioms, unsafe/meta
code, `native_decide`, `set_option`, or `import all`:

* `HomotopicalAlgebra.IsLeftQuillen.overPost` and `.underPost`;
* `HomotopicalAlgebra.IsRightQuillen.overPost` and `.underPost`;
* `CategoryTheory.Adjunction.isQuillen_overPostAdjunctionRight`;
* `CategoryTheory.Adjunction.isQuillen_underPostAdjunctionLeft`;
* `CategoryTheory.Under.isRightQuillen_map`;
* `CategoryTheory.Under.isQuillen_mapPushoutAdj`.

The adjunction terms are the existing named Mathlib constructions, not aliases or bare existential
statements. There is no second Quillen class and no new global projection instance.

## Exact statements, directions, and proof method

For `adj : F ⊣ G` with `F : C ⥤ D`, `G : D ⥤ C`, and `[adj.IsQuillen]`:

1. At `Y : D`, the over-category theorem concerns exactly
   `Over.postAdjunctionRight (Y := Y) adj`. Its adjoints are
   `Over.post F ⋙ Over.map (adj.counit.app Y)` from `Over (G.obj Y)` to `Over Y`, and
   `Over.post G` in the reverse direction. On objects the left adjoint sends `f : A ⟶ G.obj Y` to
   `F.map f ≫ adj.counit.app Y`; the right adjoint applies `G`. The proof applies
   `isQuillen_iff_isRightQuillen` and `IsRightQuillen.overPost`.

2. At `X : C`, the under-category theorem concerns exactly
   `Under.postAdjunctionLeft (Y := X) adj`. Its adjoints are `Under.post F` from `Under X` to
   `Under (F.obj X)`, and `Under.post G ⋙ Under.map (adj.unit.app X)` in the reverse direction.
   On objects the right adjoint sends `g : F.obj X ⟶ B` to `adj.unit.app X ≫ G.map g`.
   The proof applies `isQuillen_iff_isLeftQuillen` and `IsLeftQuillen.underPost`.

3. For **arbitrary** `x : X ⟶ X'`, the special theorem concerns exactly
   `Under.mapPushoutAdj x`, namely `Under.pushout x ⊣ Under.map x` between `Under X` and
   `Under X'`. No cofibration, fibration, weak-equivalence, or fibrancy assumption is put on `x`.
   The finite-colimits field of `ModelCategory C` supplies the required pushouts along `x`.
   The proof uses `Adjunction.isQuillen_iff_isRightQuillen`, already proved in §2.1.1 via the two
   model-category WFS/lifting characterizations. `Under.map x` preserves fibrations and trivial
   fibrations definitionally, because it leaves the underlying right morphism unchanged and those
   slice classes are created by the forgetful functor. This proves the target adjunction Quillen;
   no separate assumption about preservation of cofibrations by pushout is added.

The four helper lemmas similarly use the definitional descriptions of `Over.post`/`Under.post` on
left/right morphism components. There are no equality transports or fragile functor equalities.

## Source-by-binder and universe review

The pinned source was inspected directly:

* `Mathlib.AlgebraicTopology.ModelCategory.Over`: `ModelCategory.over` and `ModelCategory.under`
  create cofibrations, fibrations, and weak equivalences by the slice forgetful functors.
* `Mathlib.CategoryTheory.Comma.Over.Basic`: `Over.postAdjunctionRight` has source base `G.obj Y`
  and target base `Y`; its `to_dual` generated `Under.postAdjunctionLeft` swaps the binder roles
  appropriately and accepts the original `adj : F ⊣ G` at base `X : C`.
* `Mathlib.CategoryTheory.Comma.Over.Pullback`: `Under.mapPushoutAdj x` has left adjoint
  `Under.pushout x` and right adjoint `Under.map x`, with `[HasPushoutsAlong x]` implicit.

The theorem signatures preserve the independent universes `v u` of `C` and `v' u'` of `D`, all
left/right directions, and the class on the adjunction term. The source comparison intentionally
uses the two canonical slice forms above; it does not silently replace them by
`Over.postAdjunctionLeft` (which additionally uses a pullback) or `Under.postAdjunctionRight`
(which additionally uses a pushout). Independent confirmation that these are the desired roadmap
forms is left to the coordinator, as requested.

## Verification performed

Using the required main-checkout command and pinned Lean `4.37.0` (never system Lean 4.33):

```text
python3 .skill/tauceti-contribute/scripts/tauceti.py lake env lean \
  /workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo/.ultramath/smxrpdmaf/m2/QuillenSlices.lean
python3 .skill/tauceti-contribute/scripts/tauceti.py lake env lean \
  /workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo/.ultramath/smxrpdmaf/m2/QuillenSlicesChecks.lean
```

Both commands exited `0`; the main proof file produced no warnings or other output. The check file
is the complete proof followed by local non-vacuity tests and axiom probes. It defines, only
locally, the model structure on `Discrete PUnit` in which all three morphism classes are the
isomorphisms. Compiled examples instantiate the special theorem at the identity morphism, both
slice theorems at the identity adjunction, and consume the special theorem by explicitly installing
its result and projecting `IsLeftQuillen` for the actual `Under.pushout` functor.

`#print axioms` on all eight public declarations reports exactly
`[propext, Classical.choice, Quot.sound]` in each case. The check file has no warnings.

## Q1–Q5 and mistake-check record

* **Q1 — Mathlib duplication/general APIs:** checked. Reuses `Over.postAdjunctionRight`,
  `Under.postAdjunctionLeft`, `Under.mapPushoutAdj`, the actual slice model structures, and the
  §2.1.1 equivalences. No duplicate adjunction or Quillen predicate was defined.
* **Q2 — Tau Ceti duplication:** checked within the stated scope. Exact-name and distinctive-form
  searches found no matches in tracked `programme`, any local ref, or local `--all` history.
  GitHub open-PR metadata search for the exact phrase `Quillen adjunction` returned `0`; exact
  `Under.mapPushoutAdj` returned `0`. A broader `Quillen` metadata search returned seven unrelated
  PRs (GeneralizedCohomology, DG Lie, and exact-category topics). This is not represented as an
  exhaustive audit of every open PR diff; the coordinator had separately recorded an overlap check.
* **Q3 — hypotheses/counterexamples:** **explicitly declined**; no counterexample construction is
  claimed. No hypothesis was weakened or removed from an existing theorem, and no new hypothesis
  was added. The original adjunction is assumed Quillen only for the two general slice results.
  The special theorem deliberately quantifies over arbitrary `x`, as required.
* **Q4 — variables/binders/universes:** checked by `#check` against pinned source. Bases, source and
  target categories, dualized binders, implicit pushout existence, and left/right direction are as
  listed above. No universe unification or additional section variable was introduced.
* **Q5 — proof size/public API:** every proof is at most eight tactic lines, all declarations are
  public lemmas with explicit docstrings, and the concrete check exercises construction and use.
  The composite adjunctions remain the canonical named Mathlib data. Projection lemmas are never
  registered globally; the one downstream-style check installs the class explicitly.

No target formulation failed. An auxiliary concrete-witness model-structure construction initially
failed on default fields and proposition-valued `inferInstance` calls; those test-only errors were
corrected by explicit fields and `IsIso` proofs. Thus the two-failed-formulation HELP.md clause is
not triggered.

## Duplicates and repository boundary

Main was on `programme` at `721afb73dd0ff4e51dd9a6db91204ff8c68d6cd3` during inspection. No
matching declaration was found in current main/history/local branches, including
`model-category-recognition` and `wip`; that separate branch was not edited. No checkout, merge,
rebuild, commit, push, PR, issue, or comment was performed. Only `.ultramath/smxrpdmaf/m2/` was
written. The pre-existing untracked main `.scratch/` entry was left untouched.

## Coordinator-only remaining steps

1. Integrate `QuillenSlices.lean` with m1's Direction A file at their chosen public module location
   (adding only the two required Mathlib imports), then run a **fresh integration build** and the
   repository's normal style/axiom checks. No main integration build was run here by instruction.
2. Have an independent statement interpreter confirm that the two canonical slice forms and the
   exact `Under.mapPushoutAdj x` statement above are the intended MC §2.1.2 reading. The pullback
   over-slice and pushout under-slice variants were not separately claimed.
3. Combine with m1's independently verified identity/composite/opposite results before describing
   the whole MC §2.1.2 target as complete. Keep the target commit limited to this one topic.
