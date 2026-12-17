# WFS-3.1.1 — completion report

## Result and intended integration

Implemented exactly the four roadmap constructions for arbitrary
`F : MorphismProperty.FunctorialFactorizationData L R` in the canonical parent namespace
`CategoryTheory.MorphismProperty.FunctorialFactorizationData`. Consumers use `F.lFun`, `F.rFun`,
`F.copoint`, and `F.point`. The intended one-file addition is
`TauCeti/CategoryTheory/MorphismProperty/Factorization.lean`; the complete source is retained at
`TauCeti/CategoryTheory/MorphismProperty/Factorization.lean` within this target directory. No
file in the main checkout was edited.

`lFun` and `rFun` are exposed functors with exactly the prescribed `obj` and `Arrow.homMk map`
formulas. `copoint` has components `(𝟙 f.left, F.p.app f)` and naturality checked by separate
left/right goals; the right goal is `F.p.naturality φ` and the left reduces to `comp_id` versus
`id_comp`. `point` has components `(F.i.app f, 𝟙 f.right)`; its left naturality goal is
`F.i.naturality φ` and its right goal reduces to identities. Both square proofs use only the
factorization equation via `simp [lFun]`/`simp [rFun]`. No equality transport is used.

## Exact principal signatures

The complete output, including all sixteen public formula signatures, is in `logs/audit-final.log`.

```lean
@lFun : {C : Type u_2} → [CategoryTheory.Category.{u_1, u_2} C] →
  {L R : MorphismProperty C} → L.FunctorialFactorizationData R →
  CategoryTheory.Functor (Arrow C) (Arrow C)

@rFun : {C : Type u_2} → [CategoryTheory.Category.{u_1, u_2} C] →
  {L R : MorphismProperty C} → L.FunctorialFactorizationData R →
  CategoryTheory.Functor (Arrow C) (Arrow C)

@copoint : {C : Type u_2} → [CategoryTheory.Category.{u_1, u_2} C] →
  {L R : MorphismProperty C} → (F : L.FunctorialFactorizationData R) →
  F.lFun ⟶ Functor.id (Arrow C)

@point : {C : Type u_2} → [CategoryTheory.Category.{u_1, u_2} C] →
  {L R : MorphismProperty C} → (F : L.FunctorialFactorizationData R) →
  Functor.id (Arrow C) ⟶ F.rFun
```

Here `Arrow` and `MorphismProperty` are abbreviations in the report for the fully qualified names
shown literally in the audit output. No additional argument is hidden by `F.lFun` notation.

`#print axioms` for each of `lFun`, `rFun`, `copoint`, and `point` reports exactly
`[propext, Classical.choice, Quot.sound]`.

## Public API and concrete checks

The source provides:

- `lFun_obj`, `lFun_obj_left`, `lFun_obj_right`, `lFun_obj_hom`;
- `lFun_map_left`, `lFun_map_right`;
- the analogous six `rFun` object/map formulas;
- `copoint_app_left`, `copoint_app_right`, `point_app_left`, and `point_app_right`.

Projection formulas are computational simp lemmas. Whole-object equalities remain explicit rather
than competing with their projections as simp rules. `Consumer.lean` imports the produced module
normally and discharges representative left/right formulas with `rw`, never by unfolding the four
implementations. Its zero-diagnostic log is `logs/consumer-final.log`.

Four anonymous examples instantiate the existing surjective–injective range factorization on the
explicit map `Bool → PUnit` constant at `PUnit.unit`. They compute the `lFun` middle object and
`rFun` middle object as `Set.range` of that map, the copoint as range inclusion, and the point as
the explicit range-witness map. Thus all four definitions are exercised on actual data, without
smallness or local-presentability assumptions. This is the permitted elementary factorization on
types alternative to the small-object example.

The module documentation explicitly defers WFS realization, coalgebra/algebra, accessibility and
later §3.1.2/§3.3 results. No converse or generalization is claimed.

## Quality pass

- **Q1 Mathlib duplicates: checked.** Searched all pinned Mathlib sources by names and defining
  formulas (`Arrow.mk (F.i.app f)`, `Arrow.homMk φ.left (F.Z.map φ)`, and the corresponding `data`
  form). Fetched live Mathlib master `MorphismProperty/Factorization.lean`; it contains no `lFun`,
  `rFun`, or defining formula. A public search for `FunctorialFactorizationData` plus `lFun` found
  no result. Evidence: `logs/duplicate-local.log` and `logs/mathlib-upstream-Factorization.lean`.
- **Q2 TauCeti duplicates, main/open work: checked.** Exact-name and defining-formula searches
  covered the working tree, every local branch/remote ref and all-ref history. Open TauCeti PR
  searches for `lFun`, `rFun`, and `pointed endofunctors` returned zero. The sole open PR naming
  `FunctorialFactorizationData` (#59134) was inspected at file/patch level and only uses the type in
  unrelated homotopy-orbit work. Open Intention searches for `lFun` and `WeakFactorizationSystems`
  returned zero. Live main returned 404 for the intended new path, so no exact landed upstream
  implementation was found. Evidence: `logs/open-pr-search.json`, `logs/pr-59134-files.json`,
  `logs/open-intention-search.json`, `logs/live-main-check.txt`, and `logs/duplicate-local.log`.
- **Q3 Hypotheses: checked.** Each principal declaration needs only `C`, its category instance,
  the property indices `L R`, and `F` to state its requested type. `C`, `L`, `R` are type data,
  not proof-only assumptions; the category instance supplies composition and identities. Formula
  lemmas bind only their displayed objects/squares. There is no WFS, lifting, accessible,
  presentable, small, cardinal, universe-size, colimit/limit, coalgebra, or algebra premise. No
  necessity of component access/clearance is claimed, so no such counterexample is asserted.
  No conditional helper discharges the target and no instance was added.
- **Q4 Section variables: checked.** `#check @` output for all twenty public declarations in
  `logs/audit-final.log` shows exactly the captured binders `{C}`, `[Category C]`, `{L R}`, `F`, and
  each formula's explicit `f`, `{f g}`, `φ` as applicable. There are no unused captured section
  variables and compilation emitted no unused-variable warning. No global instance failed.
- **Q5 Proofs of at most 50 lines: checked.** Every proof is much shorter. Naturality uses one
  `ext` and two one-line component proofs; all formula lemmas are `rfl`; the square obligations are
  one simplification each. No helper or private copy was needed.

## Verification actually run

Pinned version: `Lean 4.37.0`, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`
(`logs/lean-version.log`). All checks used the required wrapper:

```text
python3 ../../../.skill/tauceti-contribute/scripts/tauceti.py --repo ../../.. lake env lean ...
```

`logs/compile-final.log`, `logs/module-build-final.log`, and `logs/consumer-final.log` are each
zero bytes: the final standalone elaboration, own-directory `.olean` generation, and independent
ordinary-import consumer emitted no diagnostics. `logs/audit-final.log` contains the exact
signature/axiom output. `logs/source-scan.log` records the final SHA256
`e01a26b814fd07fa2e2e3c920c98709bfeddffb80eae84e38fc243f2154dcd09` and no forbidden
construct matches.

The intermediate sorry-outline and its warnings, failed compilations, and their resolutions are
retained separately in `Outline.lean`, `FAILURES.md`, and `logs/`. The final source itself has no
`sorry`, new axiom, `native_decide`, `set_option`, `nolint`, fragile meta code, or typeclass trick.

**Not run:** TauCeti `verify`, the main-project build/test/lint suite, and any PR-scoped verification.
There is no claim of scoped PR verification from these standalone elaboration and import checks.
No commit, merge, dependency edit, branch switch, or main-checkout write was performed.
