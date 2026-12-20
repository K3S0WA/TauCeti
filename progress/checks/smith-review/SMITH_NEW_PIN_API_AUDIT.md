# Smith seven-file new-pin API and consistency audit

**Direction:** new-pin API compatibility, especially `Smith`, `CoproductSaturation`,
`AccessibleFactorization`, and elimination of the old SmallObject WFS helper.

## 1. Verdict and limits

The seven programme sources are byte-for-byte the sources in accepted commit
`f62b7ea33356b7c3ace8ce84f9d10fed72ab8c8c`. Against upstream main
`cb243b0c74016b297981504d752af9e54cb37fe4`, their mathematical declaration statements should stay
unchanged. The exact source comparisons below show **no new-pin-forced change to the Smith target,
coproduct-saturation statement, or accessible-factorization statements**.

The mandatory rebase edit is in `MorphismProperty/Accessible.lean`: import upstream
`TauCeti.CategoryTheory.MorphismProperty.WeakFactorizationSystem`, not the disappeared
`TauCeti.CategoryTheory.SmallObject.WeakFactorizationSystem`. The called declaration has the same
name, signature, and proof term upstream. Recognition is imported directly by `Smith.lean` and is
not part of the proposed diff.

**There is nevertheless a hard Q2/no-stacking blocker.** Independently checked live GitHub API data
shows open, unmerged PR [#59133](https://github.com/TauCetiProject/TauCeti/pull/59133) adding the
exact `TauCeti/CategoryTheory/Presentable/SmallObjectArgument.lean` path and the same general
small-object theorem as an instance. The measured seven-file package therefore cannot currently be
listed: retaining that file duplicates open work, removing it at `cb243b0c` breaks two imports, and
consuming the open PR before merge would be stacking. Section 6.2 gives the clean post-merge
six-file route.

There is also definite **post-receipt review drift**, independent of the pin: six anonymous
`example`s, one stale dependency-test comment, noncanonical `SmallObject.Functor` placement of
generic functor APIs, and one duplicated accessibility proof. Class-valued declarations need an
explicit Rule 7 instance-safety disposition before submission.

This is a source-only diagnostic. I ran **no Lean, Lake, build, test, verifier, cache, dependency,
installation, push, PR, issue, or comment command**. I did not edit coordinator worktrees, progress
files, branches, or canonical sources. Historical verification belongs only to old-pin commit
`f62b7ea33356`; no current-pin receipt or axiom claim is made here.

## 2. Exact bases and evidence

- Upstream base: `cb243b0c74016b297981504d752af9e54cb37fe4`.
- Accepted source: `f62b7ea33356b7c3ace8ce84f9d10fed72ab8c8c` (parent
  `1d6a8ac64b727b6ae196f7180bc4dad2759c9ebc`).
- Current `programme` sources have the same seven SHA-256 hashes as the accepted sources.
- Old programme pins: Lean 4.37.0, Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.
- Required main pins: Lean `4.38.0-rc1`, Mathlib
  `59eeb892afd065d2c2235b764388c2ea2f47e00b`. The target Mathlib commit is the local Git object
  whose log entry is `chore: bump toolchain to v4.38.0-rc1 (#47513)`.
- Primary local evidence: `git show` of those commits; direct `diff -u` for Tau Ceti files where
  Git's path-limited diff display proved uninformative; file hashes and line counts of the extracted
  sources. No compiler was invoked.

All 18 distinct direct Mathlib imports exist at both Mathlib pins. Only four direct import files
change, and those diffs are documentation/Verso changes only:
`Presentable/Comma.lean`, `Presentable/LocallyPresentable.lean`,
`Presentable/SharplyLT/Lemmas.lean`, and `Presentable/SolutionSetCondition.lean`.
The transitive import-closure computation contains 1,679 modules, of which 191 files differ;
therefore I do **not** claim the whole closure is identical. I inspected the focal API files and the
changes to tactics actually used by these proofs. For example, `convert` and `apply_fun` have only
documentation changes; the `rintro` internals change `List.repeat` to `List.iterate`, internal to
Mathlib. Lean 4.38 elaboration, simplification, linter, and instance behaviour remains unverified.

## 3. Accepted seven-file inventory and hashes

These are baseline hashes, not hashes of an edited or verified candidate.

| Proposed path under `TauCeti/` | Lines | SHA-256 |
|---|---:|---|
| `AlgebraicTopology/ModelCategory/Smith.lean` | 401 | `0c217cdd8746b7572cc8faf5a397cccfa16b2409ba61c996cf69762a400df867` |
| `AlgebraicTopology/ModelCategory/SolutionSetCondition.lean` | 119 | `aef50af7e9acc643300f1acd30cd6655af5569b55464c76514c83b918b687f86` |
| `CategoryTheory/MorphismProperty/Accessible.lean` | 241 | `3f62105ddac7ae158c0ed7e8a0ab116b3089b7e5fd202f767c5a663c9110141e` |
| `CategoryTheory/MorphismProperty/CoproductSaturation.lean` | 227 | `bbd7fafddaabc904cb3dce9fe1369151e59eb2f9dc5d6262a75cb0b29d5dfce4` |
| `CategoryTheory/Presentable/AccessibleColimits.lean` | 164 | `4c1c37ffb2cde1189855204b873b3ec04c4fc0f717ce724183e6621b62824e04` |
| `CategoryTheory/Presentable/SmallObjectArgument.lean` | 54 | `fe91d07207d4f28d6985a2ec41c67b5c6d8fa85ddb7ed1e34d8be5a228817b42` |
| `CategoryTheory/SmallObject/AccessibleFactorization.lean` | 583 | `7232cae779888e29a468309789d7512d46a0fa106939957856d8cc1180f48e4c` |
| **Total** | **1,789** | |

The largest file is 583 lines and the total is 1,789, well below 1,250 per file and 3,000 total.
Review edits must be followed by fresh counts and hashes, but their scale does not threaten either
bound. Upstream Recognition and upstream WFS are not counted as PR additions.

For lineage, accepted Recognition has 153 lines/hash
`2e4d32b2662d71b8b8670e973a2458c11594cd3c58c2bf8080bd4f775b48c1f5`; upstream Recognition has
150 lines/hash `b1d6cc4e66c658297a615f66db28553cddee11e5c79952f535163383ffe98e53`.
Their complete manual diff changes only the WFS import path, two module-doc lines, and one blank
line; declarations are unchanged.

## 4. Import and no-stacking map

After the one import migration, every Tau Ceti import is either in the same seven-file package or is
already at target main:

- `Smith` imports main `Recognition` and main `Presentable/LocallyPresentable`, plus proposed
  `SolutionSetCondition`, `CoproductSaturation`, and `Presentable/SmallObjectArgument`.
- `Accessible` imports main `MorphismProperty/WeakFactorizationSystem` (after migration) and
  proposed `SmallObject/AccessibleFactorization`.
- `AccessibleFactorization` imports proposed `Presentable/SmallObjectArgument` and
  `Presentable/AccessibleColimits`.
- `SolutionSetCondition`, `CoproductSaturation`, `AccessibleColimits`, and
  `Presentable/SmallObjectArgument` import Mathlib only.
- Main `Recognition` imports main `MorphismProperty/WeakFactorizationSystem`.
- Main `Presentable/LocallyPresentable` and its Tau Ceti dependency
  `Functor/KanExtension/Dense.lean` are present at main; the programme and main blobs are identical
  (`ab7a8aa270fc3847bd92344a8e627923859ea0b0` and
  `cb27aee9fbda0ae7ceabd9e647e9627da097bdd0`, respectively).

Thus the internal dependency DAG has no cycle and, considered only as an import graph, needs no
other unmerged PR. `Smith` does **not** import `Accessible` or `AccessibleFactorization`: those are
accepted package companions, not hidden proof dependencies of the model-category theorem. The exact
complete direct import existence table is in `import-existence.tsv`.

That graph does **not** overcome the separate live ownership conflict. `Smith` and
`AccessibleFactorization` both directly import the small-object module now added by open #59133.
Under the no-duplicate/no-stacking rules, the seven-file graph is consequently a baseline
measurement, not a currently submittable package.

## 5. New-pin API findings

### 5.1 Smith: statement and proof architecture stay fixed

Keep the following source statements verbatim (accepted `Smith.lean` lines in parentheses):

- `IsDenseBetween` and its per-square introduction/elimination API (43–67): each square may choose
  its own intermediate map and two squares; no uniformity or functoriality is added.
- `inf_rlp_le_rlp_of_isDenseBetween` (81): `W ⊓ J.rlp ≤ I.rlp`, not a reversed inclusion or an
  equality.
- `exists_isSmall_isDenseBetween` (221): locally presentable `C`, small `I`, two-out-of-three `W`,
  `hI : I.rlp ≤ W`, and SSC, producing small `J`, `J ≤ I.rlp.llp ⊓ W`, and density. It does not
  assume or conclude accessibility of `W`.
- `llp_rlp_le_of_le_of_isStable` (243) and `llp_rlp_eq_inf_of_isDenseBetween` (254): retain all
  closure binders and derive coproduct saturation internally; do not add
  `[IsStableUnderCoproducts (I.rlp.llp ⊓ W)]`.
- `smithModelCategory` (312) and all five exact class-identification lemmas (316, 322, 328, 340,
  349): weak equivalences `W`, cofibrations `I.rlp.llp`, fibrations
  `(I.rlp.llp ⊓ W).rlp`, trivial cofibrations `I.rlp.llp ⊓ W`, and trivial fibrations `I.rlp`.
- `exists_modelCategory_of_smith` (361): retain exactly local presentability, small `I`,
  two-out-of-three and retract stability of `W`, `hI`, stability of `I.rlp.llp ⊓ W` under cobase
  change and transfinite composition, and `SolutionSetConditionAt W I`. Its output remains a
  genuine `ModelCategory`, with weak equivalences and cofibrations identified and a small `J` with
  `J.rlp.llp = I.rlp.llp ⊓ W`. Do not replace it by a conditional helper or existence-only weaker
  model object.

Target-main Recognition supplies the same two retract arguments and
`exists_modelCategory_of_generators` used by these proofs:
[Recognition lines 54–76 and 131–150](https://github.com/TauCetiProject/TauCeti/blob/cb243b0c74016b297981504d752af9e54cb37fe4/TauCeti/AlgebraicTopology/ModelCategory/Recognition.lean#L54-L150).
`Mathlib.AlgebraicTopology.ModelCategory.Basic` is byte-identical at the two Mathlib pins.

The small-object source is also stable at the pin:
[`SmallObject/Basic.lean` lines 91–130](https://github.com/leanprover-community/mathlib4/blob/59eeb892afd065d2c2235b764388c2ea2f47e00b/Mathlib/CategoryTheory/SmallObject/Basic.lean#L91-L130),
including `HasSmallObjectArgument`, `smallObjectκ`, and
`llp_rlp_of_hasSmallObjectArgument`. The old/new Git blob is the same
`29e5477f7f7d4670711cac90edc86bd0b6ab5209`.

### 5.2 Coproduct saturation: unchanged signature and no extra premise

Keep `colimMap_mem_of_isIso_of_ne` (accepted lines 35–62) with only one selected non-isomorphism
component and arbitrary isomorphism components elsewhere. Keep the public theorem at 217–225:
`[HasCoproducts.{w} C]`, cobase-change stability, and transfinite-composition stability imply
`IsStableUnderCoproducts.{w} K` for arbitrary `w`-small index types. The `WithTop α` summand chain,
its successor pushouts, and its eventually-constant limit argument are unchanged; do not replace it
with a partial-coproduct chain or a new stability premise.

New-pin citations:

- [`TransfiniteComposition.lean` lines 222–236 and 302–318](https://github.com/leanprover-community/mathlib4/blob/59eeb892afd065d2c2235b764388c2ea2f47e00b/Mathlib/CategoryTheory/MorphismProperty/TransfiniteComposition.lean#L222-L318)
  are byte-identical to old pin (blob `a507f9185ea102a8e97ad3dba2c95844831f6459`).
- [`EventuallyConstant.lean` lines 45–57 and 252–260](https://github.com/leanprover-community/mathlib4/blob/59eeb892afd065d2c2235b764388c2ea2f47e00b/Mathlib/CategoryTheory/Limits/Constructions/EventuallyConstant.lean#L252-L260)
  are byte-identical (blob `3134546289b4fe8d07e0bd3c62aac92ca36d4f98`), including
  `IsEventuallyConstantFrom.isColimitOfIsIso`.
- `Cardinal/Order.lean` is unchanged; `exists_wellFoundedLT` remains at line 531.
- `SuccOrder.ofLinearWellFoundedLT` is still present (new `Order/SuccPred/Basic.lean` line 121;
  that file's diff is documentation/line-limit only). `WellFoundedLT.toOrderBot` remains at
  `Order/WellFounded.lean` line 470, and that source is unchanged.
- `Limits/Shapes/Preorder/WellOrderContinuous.lean` is byte-identical (blob
  `4a13bfe658f56710b6618652c77e39395219411c`).

No exact statement or proof rewrite is justified by these API diffs.

### 5.3 Accessible factorization and accessible colimits: unchanged signatures

The direct imports all remain valid at the required pin. The following implementation dependencies
are byte-identical old to new:

| New-pin source | Old = new Git blob |
|---|---|
| `SmallObject/Construction.lean` | `d554c2d31c7b831756053e87cf6e8dea9ecea7c9` |
| `SmallObject/IsCardinalForSmallObjectArgument.lean` | `509b61dd4196e7b766306eb18ada2e1ad51e6f59` |
| `SmallObject/TransfiniteIteration.lean` | `1d62b742262f6f3831386a455f64c39f2e223903` |
| `Presentable/Type.lean` | `0bd9f134a66f9825a9e3b83f5b9c87400e6450d1` |
| `Presentable/Finite.lean` | `c61d740eadc06f6e661b2bb837d2d21a55f67668` |
| `Comma/LocallySmall.lean` | `33776235181d77154c94db2de0e6553af742f35b` |

Consequently the original cells and APIs used in accepted lines 85–304 and 380–444 remain named
exactly as before: `FunctorObjIndex`, `functorMapSrc`, `functorMapTgt`, `functorObjTop`,
`functorObjLeft`, `ιFunctorObj`, `ρFunctorObj`, `iterationFunctor`, `iteration`, iteration cocones,
and their naturality/isomorphism lemmas. Do not replace these original cells by opaque lift data.

The changed presentability files are documentation-only at the declarations used here:

- [`Presentable/Basic.lean` lines 56–84 and 117–129](https://github.com/leanprover-community/mathlib4/blob/59eeb892afd065d2c2235b764388c2ea2f47e00b/Mathlib/CategoryTheory/Presentable/Basic.lean#L56-L129):
  cardinal accessibility, transport along natural isomorphism, and accessibility at some cardinal.
- [`Presentable/Comma.lean` lines 97–106](https://github.com/leanprover-community/mathlib4/blob/59eeb892afd065d2c2235b764388c2ea2f47e00b/Mathlib/CategoryTheory/Presentable/Comma.lean#L97-L106):
  `Comma.isCardinalPresentable_mk`, the exact source of `isCardinalPresentable_arrowMk`.
- [`Presentable/SharplyLT/Lemmas.lean` lines 107–119](https://github.com/leanprover-community/mathlib4/blob/59eeb892afd065d2c2235b764388c2ea2f47e00b/Mathlib/CategoryTheory/Presentable/SharplyLT/Lemmas.lean#L107-L119):
  `Cardinal.SharplyLT.exists_of_pair`.
- [`Presentable/SolutionSetCondition.lean` lines 37–43](https://github.com/leanprover-community/mathlib4/blob/59eeb892afd065d2c2235b764388c2ea2f47e00b/Mathlib/CategoryTheory/Presentable/SolutionSetCondition.lean#L37-L43):
  `SolutionSetCondition.of_isCardinalAccessible`, used by the SSC module.
- `ConcreteCategory/Basic.lean` and `CategoryTheory/Types.lean` are unchanged.
  `ConcreteCategory/Notation.lean` adds the separate `⇓` notation and refactors delaboration; it
  does not remove or change the `↾` notation or `ConcreteCategory.ofHom` used by the Type witness.

The named factorization `llpRlpFactorizationData` and its cardinal/uniform accessibility outputs
keep their exact independent cardinals: the iteration uses `I.smallObjectκ`, while the supplied
`κ` controls endpoint presentability and accessibility. Do not silently identify those cardinals.

## 6. Exact actionable drift

### 6.1 Mandatory upstream WFS migration

Old accepted `SmallObject/WeakFactorizationSystem.lean` (32 lines, SHA-256
`e81e610f7e466e0a4ae760d0a18844b116f29134d3de63e073bbdfafd70f65a5`) must not be copied.
Delete it from the proposed scope. In `MorphismProperty/Accessible.lean` line 11, replace

```lean
public import TauCeti.CategoryTheory.SmallObject.WeakFactorizationSystem
```

with

```lean
public import TauCeti.CategoryTheory.MorphismProperty.WeakFactorizationSystem
```

[The upstream declaration](https://github.com/TauCetiProject/TauCeti/blob/cb243b0c74016b297981504d752af9e54cb37fe4/TauCeti/CategoryTheory/MorphismProperty/WeakFactorizationSystem.lean#L28-L30)
and the old declaration have byte-identical text from `lemma` through the proof:

```lean
lemma isWeakFactorizationSystem_llp_rlp (T : MorphismProperty C)
    [HasFactorization T.rlp.llp T.rlp] : IsWeakFactorizationSystem T.rlp.llp T.rlp :=
  { rlp := rlp_llp_rlp T, llp := rfl }
```

Only documentation and the removal of an unused universe variable differ. Therefore the call at
accepted `Accessible.lean` line 112 stays unchanged, as do Smith's calls through upstream
Recognition. One declaration owner remains: upstream
`TauCeti/CategoryTheory/MorphismProperty/WeakFactorizationSystem.lean`.

### 6.2 Hard ownership blocker: open #59133 owns the small-object file

At the GitHub API read on 2026-12-20, [#59133](https://github.com/TauCetiProject/TauCeti/pull/59133)
was `state = open`, `draft = false`, `merged = false`, at head
`1ace9c7a7bc28a7ad3fe4353c531f35575b966ac`. Its complete files API says it adds
`TauCeti/CategoryTheory/Presentable/SmallObjectArgument.lean` (40 lines). The raw head source has:

```lean
instance hasSmallObjectArgument_of_isSmall {C : Type u} [Category.{v} C]
    [IsLocallyPresentable.{w} C] (T : MorphismProperty C) [IsSmall.{w} T] :
    HasSmallObjectArgument.{w} T
```

[Exact PR-head source](https://github.com/fNeugebauer/TauCeti/blob/1ace9c7a7bc28a7ad3fe4353c531f35575b966ac/TauCeti/CategoryTheory/Presentable/SmallObjectArgument.lean).
This is the same conclusion as accepted `hasSmallObjectArgument_of_isLocallyPresentable`
(`Presentable/SmallObjectArgument.lean` lines 33–34), up to the declaration/binder name and the
appropriate instance modifier. The PR proof uses `ObjectProperty.le_isCardinalPresentable`; the
accepted proof obtains cardinal bounds through `coyoneda`, but that implementation difference does
not make them different public results. The old comment "Local dependency-test duplicate" is thus
confirmed as an ownership warning, not just a style problem.

There are ten downstream accepted calls to the old name: six in `Smith.lean` (226, 298, 299, 331,
344, 372), three in `AccessibleFactorization.lean` (461, 476, 511), and one in `Accessible.lean`
(109–110). At current `cb243b0c` main the file is absent, so simply dropping the local file leaves
those imports unresolved. Importing the unmerged PR version would make the package stacked.
Publishing the accepted file independently would duplicate both its path and its theorem.

The clean route is therefore:

1. **Wait for #59133 to merge or for ownership otherwise to be explicitly resolved.** Do not open a
   competing PR, comment, issue, or force a pseudo-independent copy.
2. After merge, start again from the then-current main and pins, removing the 54-line local module.
   The conditional baseline becomes **six files / 1,735 lines** (`1,789 - 54`), with the landed
   small-object file imported from main rather than counted in the PR. This is arithmetic on the
   accepted baseline, not a verified candidate measurement against a future main.
3. Consume the exact landed declaration, not necessarily today's head. Its module path is already
   the path imported by Smith and AccessibleFactorization, so those imports remain verbatim. If the
   declaration remains the displayed instance, the ten local `HasSmallObjectArgument` installations
   can use inference rather than the old named theorem; removal versus `inferInstance` must be
   elaborated, not guessed. The existing `Fact I.smallObjectκ.IsRegular` installations remain
   meaningful and must be checked in context.
4. Rerun the complete API/ownership/receipt audit at that newer base. The PR description's old-pin
   targeted build supplies no current-pin verification credit for Smith.

### 6.3 Required current-review repairs (not pin drift)

| Location | Action | Source rule/evidence |
|---|---|---|
| `Smith.lean` 72–77 | Change the anonymous density `example` to a named non-vacuity lemma (candidate name `isDenseBetween_discrete_fin_two`), preserving its statement and proof. | RULES §6.9. |
| `Smith.lean` 379–399 | Name the Type witness (candidate `exists_modelCategory_type_top`). Narrow its docstring to the proposition actually returned: this statement identifies weak equivalences as `⊤`; it does not return a cofibration equation. Alternatively, a separately justified statement extension would need verification. | §6.3 and §6.9. |
| `SolutionSetCondition.lean` 115–117 | Name the discrete two-identity witness (candidate `solutionSetConditionAt_discrete_fin_two`). | §6.9. |
| `Accessible.lean` 191–193 | Delete the anonymous Type example rather than renaming it: `AccessibleWFSChecks.isAccessibleWFS_type_zero` at 210 already has the same statement and proof. | §6.1 and §6.9. |
| `AccessibleFactorization.lean` 571–578 | Name the two empty-to-singleton accessibility non-vacuity lemmas (candidates ending `_emptyToUnit`), preserving both statements and proof terms. | §6.9. |
| `Presentable/SmallObjectArgument.lean` 30 | Preferred route: remove this module after #59133 lands and consume the landed instance. If ownership is instead explicitly released while this file remains, delete `/- Local dependency-test duplicate; not for submission. -/`; it is stale process text. Do not retain a duplicate merely by cleaning the comment. | Live #59133 and submission source hygiene. |
| `Presentable/AccessibleColimits.lean` 27 and 137 | Delete the outer `namespace SmallObject` / matching `end SmallObject`. Keep the declarations written as `Functor.colimitPreservePointIso`, `Functor.colimitPointwiseIso`, `Functor.colimitPostIso`, `Functor.colimitPostIso_hom`, `Functor.isCardinalAccessible_colimit`, and `Functor.isCardinalAccessible_of_isColimit`; this moves their full names from `CategoryTheory.SmallObject.Functor.*` to canonical `CategoryTheory.Functor.*` without changing statements or proofs. Existing `Functor.*` call sites remain textually unchanged. | §6.10 and canonical generic-helper placement. |
| `AccessibleFactorization.lean` 507–524 | Prove the uniform-cardinal existential by specializing `llp_rlpFactorizationData_Z_isCardinalAccessible I κ'` after installing the endpoint instances, rather than reinstalling `HasSmallObjectArgument`/regularity and repeating `change` plus `isCardinalAccessible_iterationCompLeft`. Remove the then-unused local `IsCardinalAccessibleCategory` installation (bind that uniformization output as `_hC`) only after the specialization is checked. | §6.1/§6.8: one general proof, then specialize. |

The namespace change is new public naming, not a compatibility alias; no forwarding namespace or
alias should be added. The proposed witness names are candidates, not declarations created or
collision-checked by this run.

### 6.4 Rule 7 class-conclusion audit still open

The following are already real instances and should stay local/global exactly as scoped unless a
checked simplification says otherwise: the private Smith smallness instances, Arrow local-smallness
and colimit instances, small-object continuity instances, and the source-local empty-to-singleton
presentability instances.

Other declarations return classes but are currently `theorem`/`lemma`, notably:

- `hasSmallObjectArgument_of_isLocallyPresentable` (`SmallObjectArgument` 33);
- `isStableUnderCoproducts_of_isStableUnderTransfiniteComposition`
  (`CoproductSaturation` 217);
- `isWeakFactorizationSystem_isomorphisms_top` (`Accessible` 155);
- the explicit accessibility constructors in `AccessibleFactorization` and
  `AccessibleColimits`, and the factorization/accessor projections in `Accessible`.

For the first item, #59133 already proposes the appropriate actual instance; the clean solution is
to consume that landed instance, not convert the accepted duplicate into a competing global
instance. The coproduct and isomorphisms/top conclusions also have determined outputs and no added
premise, so they are plausible genuine instances. Projection/accessor facts can instead deserve
documented lemma status because their non-class proof argument cannot drive safe synthesis. Do not
mechanically globalize every
accessibility helper: nested endpoint-presentability premises and specialization instances can
create search loops or expensive synthesis. Before listing a branch, convert each safe general
constructor to an actual `instance`, then remove redundant local `let _` installations only where
inference is demonstrated, or record the concrete reason an instance cannot safely fire. This needs
an elaboration and instance-smoke test and is **not** claimed complete here. No new concrete-example
global instance is proposed.

## 7. `SolutionSetConditionAt` visibility

`SolutionSetCondition.lean` uses `public section` but does not expose the body of
`SolutionSetConditionAt` with `@[expose]`. That is compatible with the current downstream source.
There is no `import all` in any proposed file, and none is needed:

- Smith forms `hW : SolutionSetConditionAt W I` without unfolding it.
- `smithSolutionSet`, its smallness/inclusion/factorization APIs use only
  `hW.exists_solutionSet` (Smith lines 100, 105, 109, 117).
- The concrete Type witness constructs SSC using `.of` (line 393).

Those are public theorem APIs, so an ordinary import is sufficient; the old direct-body workaround
must not be reintroduced. Preserve `of`, `exists_solutionSet`, and source-antitonicity `anti`; do
not invent monotonicity in `W`. A future ordinary-import consumer should nevertheless be compiled
as a regression check once allowed.

## 8. Semantic cells, equations, and non-vacuity to preserve

1. Density remains per-square (`a ≫ b = sq`), not a global retraction/density reduction and not a
   functorial choice.
2. Coproduct components away from the selected index need only be isomorphisms, not identities.
   Coproduct saturation remains valid for arbitrary `w`-small index types, not just finite or
   partial coproducts.
3. Keep `FunctorObjIndex`'s original generator/top/bottom/commutativity cells, `squaresEquiv`, the
   explicit comparison injections, and naturality of `cellCoproductIso` and the one-step pushout.
   The documented optional one-step middle-object formula `X ⊔ Y` remains unformalized.
4. Keep the small-object regular cardinal separate from the endpoint-accessibility cardinal. Do not
   add an accessibility assertion for `W`, an HTT facility/cardinality shortcut, or the disproved
   SSC-to-accessibility inference.
5. Keep all five Smith class equations and the named model structure before the existential
   corollary. Preserve the exact existential nesting of the small generating `J` in the final
   statement.
6. Preserve the concrete discrete identities property, the empty-to-singleton `Type` generator,
   `ConcreteCategory.ofHom (TypeCat.Fun.mk ...)`, `boolUnitArrow`, and the definitional factorization
   equations. The existing named `rfl` lemmas for these definitions are real API lemmas, not a
   reason to unfold arbitrary definitions at every call site. There is no Slice witness in these
   seven accepted files; none should be fabricated as an existing source feature.
7. Every documented `change` currently has a local construction comment; the review repairs should
   not add undocumented unfolding or replace construction-making proofs with HEq/casts.

## 9. Proposed complete Q1–Q5 treatment

This is an approach for the eventual PR block, not a claim that the block is now green.

- **Q1 — Mathlib duplicates:** search exact names and mathematical content at Mathlib `59eeb892`.
  Recheck the six canonical `CategoryTheory.Functor.*` names after the namespace move, the generic
  coproduct saturation theorem, and the locally-presentable small-object theorem. The focal
  SmallObject sources contain no locally-presentable `HasSmallObjectArgument` duplicate, and no
  coproduct-from-transfinite-composition duplicate was found in the scoped source search. Exact-name
  absence alone is not a completed semantic Q1.
- **Q2 — Tau Ceti duplicates and ownership:** `changed`/blocked — the supplied three exact PR
  searches found no Smith/coproduct/WFS-helper match, #7256 is programme-owned, and `pr/smith` is
  404, but the broader semantic/path check independently found open #59133 duplicating the exact
  small-object file and result. Q2 therefore cannot pass for the seven-file package. Search main and
  every live open PR again after ownership changes, including all newly renamed
  `CategoryTheory.Functor.*` declarations. Recognition and generic WFS remain main-owned, never
  duplicated. No public action is claimed.
- **Q3 — hypotheses:** audit every declaration, not just the main theorem. Supply real countermodels
  or an honest `declined`/exact `needed to state` reason for local presentability, smallness,
  two-out-of-three, retract stability, `hI`, both closure classes, SSC, regularity, endpoint
  presentability, and each colimit/local-smallness premise. Never use "the conclusion implies it" as
  a counterexample. Positive Type/discrete examples establish non-vacuity, not minimality. The
  dedicated Q3 audit must be incorporated before this item can be `checked`; this report supplies no
  fabricated counterexamples and does not infer accessibility of `W` from SSC.
- **Q4 — section variables:** compare each declaration's actual use with its section context and
  `omit`/`include`, especially the Smith `include hI hJ hd`, the deliberately omitted filtered-colimit
  and local-smallness instances in the representable lemmas, and the independent small-object and
  accessibility cardinals. Run the repository section-variable and unused-instance linters after the
  namespace/proof specialization edits; source inspection alone is not a final Q4 pass.
- **Q5 — proof length:** a conservative source scan of every declaration-header to next-declaration
  interval found a maximum of 35 lines (all therefore below 50 even before removing documentation
  from the count). The duplicated uniform-cardinal proof should become shorter. Re-run the actual
  repository proof-length check on the final diff; do not turn helper extraction into duplicated
  50-line proofs.

The eventual block must use the required prefixes literally (`changed`, `checked`, `declined`, or
`n/a`) and live next to a valid new receipt. At present Q3, Q4, final semantic Q1/Q2, and final Q5
cannot honestly be marked complete.

## 10. Remaining steps before any receipt or branch listing

1. Do not list the current seven-file package. Wait for #59133 to land, or for an explicit ownership
   resolution that gives an actually duplicate-free route. If it lands, use the conditional
   six-file/1,735-line baseline and the exact landed instance.
2. Coordinator then prepares a fresh checkout at the required current main (this audit's fixed base
   was `cb243b0c`, whose pins are Lean 4.38.0-rc1 / Mathlib `59eeb892`). No setup was attempted here;
   a later merge requires a later-base re-audit rather than blind reuse.
3. Before any Lean/Lake/build/test/verifier/cache invocation, satisfy the actual `df` gate: at least
   60 GiB free, with cleanup aimed at 100 GiB if cleanup is needed. The supplied current 37 GB
   reading prohibits all those operations in this run.
4. Apply the mandatory WFS import migration and the justified review repairs; decide every
   class-valued declaration's instance status without strengthening a theorem statement. Do not copy
   Recognition or the old SmallObject WFS helper, and do not add compatibility aliases/imports or a
   competing small-object instance.
5. Recompute per-file line counts and SHA-256 hashes and the exact two-parent diff. Confirm only the
   intended `TauCeti/` paths are candidate additions/modifications and no unmerged external
   dependency remains.
6. On committed Tau Ceti-only changes, run the warning-fatal scoped module checks and full scoped
   verifier, including axiom checks. Add an ordinary-import SSC/Smith consumer, named-class-equation
   consumers, concrete witness consumers, and instance-loop/safety checks. Preserve any exact error
   output rather than claiming success.
7. Complete Q1–Q5 with real hypothesis evidence and refresh live ownership immediately before
   submission. Only after those checks should a receipt, branch publication, or PR be considered.

## 11. Evidence files in this member directory

- `proposed-source-sha256.txt`, `accepted-source-sha256.txt`, `proposed-source-lines.txt`.
- `import-existence.tsv`, `imports.tsv`, `import-modules.txt`.
- `diffs/all-direct-mathlib-imports.diff`, `diffs/mathlib-closure.name-status`,
  `diffs/used-tactics.diff`, `diffs/wfs-old-to-upstream.diff`.
- `focus-dependency-blobs.txt`, `tau-dependency-blobs.txt`, `new-pin-citations.txt`.
- `soa-old-call-sites.txt` and the exact raw reference source
  `sources/pr-59133/SmallObjectArgument.lean`, fetched read-only from PR head `1ace9c7a7b`.
- `proof-length-upper-bounds.txt` records the source-only Q5 interval scan.
- Extracted read-only sources under `sources/`; no compiled output was created.
