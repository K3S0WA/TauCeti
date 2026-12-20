# Independent `CoproductSaturation` packaging and ownership review

## Outcome and verification boundary

The packaging candidate is `CoproductSaturation.lean` in this directory. It preserves the complete historical proof and makes one declaration-header review change: the final class-valued declaration is a **named low-priority instance**, rather than a theorem, and its `HasCoproducts` binder moves to the following line to preserve the donor's 97-character maximum line length. `instance-policy.diff` contains the complete two-source-line diff; there are no other edits, declarations, imports, hypotheses, or examples.

This is a source candidate, not a compilation claim. Lean 4.38.0-rc1 and the matching setup were not available for authorized use, so no Lean, Lake, build, replay, verifier, cache, installation, commit, branch, push, PR, issue, or comment command was run. New-pin elaboration, warnings, declaration listing, instance synthesis/performance, axioms, and downstream checks remain explicitly unrun.

The exact proof-preservation direction independently supplied the byte-identical 227-line donor in `../m1/CoproductSaturation.lean` with `PROOF_PRESERVATION.md` and a 23-file API manifest. This review also extracted and checked the donor independently as `historical-CoproductSaturation.lean`. The candidate here differs from it only at the final declaration keyword.

| Artifact | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| Historical source and proof base | 227 | 11,152 | `bbd7fafddaabc904cb3dce9fe1369151e59eb2f9dc5d6262a75cb0b29d5dfce4` |
| Packaging candidate | 227 | 11,171 | `2620aca2becf214a95ed72d75b3912275855df334128eac46f8534e67313131a` |
| Complete instance-policy diff | 13 | 871 | `6c164e1f427fb707cb776a68b67046dc07dc52e810d1562cd25421949a3c718d` |

The exact edit is:

```diff
-theorem isStableUnderCoproducts_of_isStableUnderTransfiniteComposition [HasCoproducts.{w} C]
-    (K : MorphismProperty C) [K.IsStableUnderCobaseChange]
+instance (priority := low) isStableUnderCoproducts_of_isStableUnderTransfiniteComposition
+    [HasCoproducts.{w} C] (K : MorphismProperty C) [K.IsStableUnderCobaseChange]
```

`DECLARATION_OBLIGATIONS.tsv` records all 15 declarations individually. The other 14 declarations are byte-preserved. No map/isomorphism helper was promoted to a global instance.

## Pins and source identity

- Upstream main: `352ad0f9ef3c32897803a9a5485c3d714919d2a0`.
- Main toolchain: `leanprover/lean4:v4.38.0-rc1`.
- Main Mathlib pin: `59eeb892afd065d2c2235b764388c2ea2f47e00b`.
- Historical source commit: `f62b7ea33356b7c3ace8ce84f9d10fed72ab8c8c`.
- Historical toolchain and Mathlib: Lean 4.37.0 and `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.
- Historical Git blob ID: `4769f87ed90ecd4ebf6d1d3b1c96acaedee4fe50`; the supplied hash and the table above are content SHA-256 values, not Git blob IDs.

The candidate has exactly the three required public imports and no Tau Ceti import:

| Import at new pin | Old = new Git blob | Lines / SHA-256 at new pin |
|---|---|---|
| `Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition` | `a507f9185ea102a8e97ad3dba2c95844831f6459` | 439 / `811fe0d7c4e4e6cffe40e57b131eb22215a06e6d397e3e27f970970783dab381` |
| `Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant` | `3134546289b4fe8d07e0bd3c62aac92ca36d4f98` | 297 / `286a49eed0d2657d61779b397e0d4fcec8452c6d84a705f91a75b11ff9538cae` |
| `Mathlib.SetTheory.Cardinal.Order` | `fc448cb5ee96a57d6bf665d7f73c67ee5617595a` | 725 / `1ef2900972377fdfd56dd103efc127f70cc78f181a1c857977945798aca39a41` |

Thus there is no direct-import source diff at the new pin. The parallel source audit additionally compared the transitive API-bearing files; unchanged sources still are not compiler evidence. No SmallObjectArgument, AccessibleFactorization, Recognition, SmallObjectWeakFactorizationSystem, Smith, Quillen, or other Tau Ceti dependency occurs.

## Q1: pinned-Mathlib semantic review

`evidence/q1-source-search.txt` is the exact result log at `59eeb892…`. Exact searches for `colimMap_mem_of_isIso_of_ne`, the final declaration name, `CoproductChain`, and `summandChain` returned no source match. Generic searches found no `colimMap`/`Sigma.map` membership declaration with the distinguished-generator hypothesis.

The closest existing APIs are not the proposed implication:

- [`MorphismProperty/Limits.lean`](https://github.com/leanprover-community/mathlib4/blob/59eeb892afd065d2c2235b764388c2ea2f47e00b/Mathlib/CategoryTheory/MorphismProperty/Limits.lean#L796-L888) defines `IsStableUnderCoproductsOfShape`, its `Sigma.map` constructor, and `IsStableUnderCoproducts`; it assumes stability rather than deriving it from cobase change and transfinite composition.
- [`MorphismProperty/TransfiniteComposition.lean`](https://github.com/leanprover-community/mathlib4/blob/59eeb892afd065d2c2235b764388c2ea2f47e00b/Mathlib/CategoryTheory/MorphismProperty/TransfiniteComposition.lean#L222-L399) defines transfinite-composition stability and its filtered-colimit route; it does not state the coproduct theorem.
- [`MorphismProperty/LiftingProperty.lean`](https://github.com/leanprover-community/mathlib4/blob/59eeb892afd065d2c2235b764388c2ea2f47e00b/Mathlib/CategoryTheory/MorphismProperty/LiftingProperty.lean#L63-L97) proves directly that left lifting classes are cobase-change and coproduct stable. This is a specialized producer, not the arbitrary-`K` theorem.
- `SmallObject/TransfiniteCompositionLifting.lean`, `SmallObject/Basic.lean`, and `IsCardinalForSmallObjectArgument.lean` concern transfinite compositions **of pushouts of coproducts of supplied generators**, and inclusion in a left lifting class. They do not eliminate the coproduct construction from an arbitrary property already known to satisfy the two closure hypotheses.
- `MorphismProperty/FunctorCategory.lean` transports existing stability to functor categories; concrete monomorphism results in `Types/Monomorphisms.lean`, `GrothendieckAxioms/Colim.lean`, and `GrothendieckCategory/Monomorphisms.lean` are special cases.

Q1 conclusion is scoped to these exact searches and the mathematical-content source review above: no same-content prerequisite was found. It is not a claim of machine-certified whole-library semantic absence.

## Q2: actual main trees and live open-PR files

### Main

A direct GitHub Contents API request for the exact target at `352ad0f9…` returned **404 Not Found** at `2026-12-20T14:48:04Z` (`evidence/main-coproduct-target.json`). A root-scoped local `ls-tree` independently returned no target path.

The non-truncated Contents listing for `TauCeti/CategoryTheory/MorphismProperty` returned 200 in the same request batch. It contains `Cokernel.lean`, `Colimits.lean`, `Ind.lean`, `LiftingProperty.lean`, `Limits.lean`, `Local.lean`, `Over.lean`, `WeakFactorizationSystem.lean`, and `Representable/` (`Basic.lean` and `Over.lean` below it), but no `CoproductSaturation.lean`. All listed top-level Lean sources were downloaded to `evidence/main-morphism-property-sources/` and content-searched. The only coproduct-stability declaration there is `IsStableUnderCoproducts.inf`; no final theorem or distinguished-generator helper occurs. `Presentable/` has no `SmallObjectArgument.lean` on main.

The separate recursive tree response had `truncated: true` with 62,002 entries, so it was **not** used for semantic-absence or root-file claims.

At the final refresh, live upstream main had advanced from the task-pinned `352ad0f9…` to `2dff457a7e804ea7005581a0250ae2bf38c2f644`. The requested base is not silently changed in this report. A direct Contents request at the newer head also returned 404 for the target at `2026-12-20T15:17:42Z` (`evidence/live-head-target.txt`). Raw `lean-toolchain` and manifest reads at that head confirm the same Lean 4.38.0-rc1 and Mathlib `59eeb892…` pins (`evidence/live-head-toolchain.txt` and `evidence/live-head-manifest.txt`). Any later integration must refresh main and ownership again rather than treating either head as permanently current.

### Live PR searches

GET responses were first captured at `2026-12-20T14:45:13–24Z`; the exact three, broad stability, and broad `colimMap` searches were repeated at `2026-12-20T15:15:54–56Z` with identical counts and hit numbers. All returned `incomplete_results: false`:

| Open-PR lexical query | Count |
|---|---:|
| `CoproductSaturation` | 0 |
| `colimMap_mem_of_isIso_of_ne` | 0 |
| `isStableUnderCoproducts_of_isStableUnderTransfiniteComposition` | 0 |
| `CoproductChain` | 0 |
| `summandChain` | 0 |
| `coproduct transfinite` | 0 |
| `IsStableUnderCoproducts` | 2: #59149, #63519 |
| `colimMap` | 3: #63520, #59127, #59097 |

For every hit above, and for the disputed dependency #59133, live metadata and complete changed-file lists were saved as `evidence/pr-NUMBER.json` and `evidence/pr-NUMBER-files-1.json`; every count was below 100 files. The final recheck saved fresh metadata/patches as `evidence/recheck-pr-NUMBER.json` and `evidence/recheck-pr-NUMBER-files.json` and re-read every hit's files. The head SHAs and two changed PR file lists below are from that final recheck where newer data differed.

| PR | Live head and actual relevant files | Disposition |
|---|---|---|
| #59133 | `1ace9c7a7bc28a7ad3fe4353c531f35575b966ac`; eight files, including added `CategoryTheory/Presentable/SmallObjectArgument.lean` and `MorphismProperty/IsSmall.lean`; the other six are simplicial-set/spectra files | No coproduct file/declaration and no import from this candidate. This generic prerequisite has no Smith/#59133 dependency or stack. |
| #59149 | `433288c53c842dc4a2dd5f6f69359de734494d49`; six files, including `MorphismProperty/Colimits.lean`, `IsSmall.lean`, and spectra factorization files | Adds specialized `isStableUnderCoproducts_isomorphisms`, not the generic theorem. This is a real instance-priority reason, not an ownership collision. |
| #63519 | `06b36e3d15f2fcf80d5d990a8861db1b8caa4baf`; added `CategoryTheory/Preadditive/Coproduct.lean` and `CategoryTheory/Triangulated/CoproductTriangle.lean` | Proves coproducts of distinguished triangles and a specialized `ObjectProperty.trW` coproduct-stability instance from an existing object-level closure assumption. The final refresh included both new files; neither is the generic theorem or distinguished-cell helper. |
| #63520 | `3f3a6ff148c4fc0b465e6ae32be3802a7b4bcdaf`; added `CategoryTheory/Localization/Coproducts.lean` and modified `CategoryTheory/MorphismProperty/Colimits.lean` | Its public `MorphismProperty.sigmaMap_mem`, now in `Colimits.lean`, already **assumes** `[W.IsStableUnderCoproductsOfShape J]`; it does not derive that class from transfinite composition. The donor's `CoproductChain.sigmaMap_mem` is private and has no public-name collision. The final refresh checked both files. |
| #59127 | `cd9a8f373eafc55c90352492083ba4bdf0bb5f31`; seven spectra/`MorphismProperty/LiftingProperty.lean` files | Uses existing colimit maps and explicit cell-complex inclusions; no generic coproduct-saturation declaration. |
| #59097 | `7ffbc843f525803a860397edf3debf2323ba7c59`; six singular/principal/associated-bundle files | No tracked coproduct/transfinite declaration in the supplied patches; unrelated mathematical topic. |

All six PRs were open and non-draft at capture time. These are lexical PR searches followed by actual patch/file review, not a claim that an unmentioned arbitrary patch has been semantically excluded by GitHub's search index.

## Namespace and instance review under Rule 7

**Decision: the final result should be the named low-priority instance in the candidate.** Its conclusion `IsStableUnderCoproducts.{w} K` is a class, and all three mathematical prerequisites already use instance-implicit binders. Keeping `K` as an explicit argument preserves the historical argument order and still determines it from the target. The declaration name, universe parameters, docstring, field, proof, and explicit-call type are unchanged; `theorem` callers can still name the constant explicitly. No Smith branch was used or compiled, so downstream compatibility is source-level, not tested.

Why low priority rather than default priority:

1. Mathlib has direct `T.llp` coproduct-stability instances, which should not be displaced by a costly search through transfinite composition.
2. Live #59149 adds `isStableUnderCoproducts_isomorphisms`, a specialized consequence of this generic theorem. Normal-priority specialized instances and main's `IsStableUnderCoproducts.inf`/inverse-image routes should be tried before the generic route.
3. The candidate itself unfolds the class field using `IsStableUnderCoproductsOfShape.mk`; it never calls itself.

The prerequisite graph inspected at the pin has edges

`Coproducts K → HasCoproducts C`, `Coproducts K → CobaseChange K`, and `Coproducts K → Transfinite K`.

The cited Mathlib producers of cobase-change stability use pushouts, isomorphisms/epimorphisms, intersections, lifting classes, or functor categories. The transfinite route uses multiplicativity, isomorphism respect, and filtered-colimit stability. No inspected producer has an edge back to `IsStableUnderCoproducts K`; hence no structural cycle was found. Actual typeclass timing, ambiguity behavior, and generic `#synth` success remain a required matching-toolchain check, not a proven performance result.

The three well-order-continuity declarations remain private instances because the construction uses inference internally. `isIso_map_of_eq`, `isIso_summandChain_map`, and `sigmaMap_mem` remain private lemmas. There is no mechanically exported isomorphism instance.

## Q3: significant hypotheses and countermodels

These are ordinary mathematical models, not uncompiled Lean witness declarations added to canonical code.

### checked — base category and formulation data

`C` with its category structure and `K : MorphismProperty C` are needed to state the target. `α`, the diagrams, the natural transformation, and the selected index are data, not optional closure premises.

### declined — global `[HasCoproducts.{w} C]`

No valid counterexample with this sole global premise removed was established. It is not needed merely to write `IsStableUnderCoproducts`, whose fields can quantify over existing coproduct cocones, so “needed to state” would be false. A pointwise-coproduct strengthening is a separate statement and is not silently substituted. Retention is exact-source policy, not a claimed proof of logical minimality.

### checked — cobase-change stability is indispensable

In `Set`, let `a : ∅ → 1` be the initial-to-singleton map. Let `K` consist of isomorphisms and arrows isomorphic to `a` in the arrow category. `Set` has small coproducts. `K` is stable under transfinite composition: in any well-order-continuous chain with each successor step in `K`, there can be at most one non-isomorphism step. Before it all objects are empty, after it all are singletons, and all intervening maps are isomorphisms. At successor limits the relevant colimits are consequently the same empty or singleton stage up to isomorphism. The total map is therefore either an isomorphism or arrow-isomorphic to `a`.

Cobase stability fails: pushing out `a` along `∅ → 1` gives a one-point inclusion `1 → 2`, not in `K`. Coproduct stability also fails: the coproduct of two copies of `a` is `∅ → 2`, not in `K`. Thus the theorem fails when only cobase stability is removed.

The same model refutes dropping cobase stability from `colimMap_mem_of_isIso_of_ne`: over `Bool`, take the selected component `a : ∅ → 1` and the other component `id : 1 → 1`. The resulting coproduct map is `∅ → 2`.

### checked — transfinite-composition stability is indispensable

Again in `Set`, let `K` contain isomorphisms and all cobase changes of `a`, closed under arrow isomorphism. Its non-isomorphisms are one-point extensions `X → X ⊔ 1` up to isomorphism. A further cobase change along `X → Y` is the one-point extension `Y → Y ⊔ 1`, so `K` is cobase stable and `Set` supplies coproducts.

The second inclusion `1 → 2` is a cobase change of `a`, but the two-step total map `∅ → 1 → 2` is neither an isomorphism nor a one-point extension. Hence `K` is not multiplicative and cannot be transfinite-composition stable. The coproduct `a ⊔ a : ∅ → 2` is also outside `K`, so the conclusion fails.

### checked — the distinguished-cell and non-selected-isomorphism premises

For the private `hf : ∀ i, K (f i)` premise, take `K` to be isomorphisms, a singleton index, and `f = a`; the coproduct map is again `a`, not an isomorphism. For `colimMap_mem_of_isIso_of_ne`, the two-component `Bool` diagram in the first model also gives a direct counterexample when `hi` is omitted and `K` is isomorphisms. To test `h`, place an identity in the distinguished source-empty component and the non-isomorphism `a` in another component; the induced coproduct map is non-invertible.

`[HasColimit X]` and `[HasColimit Y]` are needed to state the exact canonical `colimMap τ` expression used here. Replacing them by explicit cocones is a different formulation, not a premise removal in this file.

### declined — private stage-structure removal

No separate removal countermodels are claimed for the internal `LinearOrder`, `SuccOrder (WithTop α)`, `OrderBot (WithTop α)`, and `WellFoundedLT α` section data. They are retained exactly as construction invariants, not advertised as independently minimal or leaked into the final signature. In the public result they are generated locally from `exists_wellFoundedLT α`, so a public-premise counterexample would not directly test removal of those private data.

## Q4: binders, section variables, universes, and formulation

| Declaration group | Exact retained variables |
|---|---|
| Global | `{C : Type u} [Category.{v} C]`; independent `w v u`. |
| Public `colimMap…` | `[K.IsStableUnderCobaseChange]`, `{α : Type w}`, `{X Y : Discrete α ⥤ C}`, `[HasColimit X] [HasColimit Y]`, `τ`, `i`, `hi`, `h`; no coproduct or transfinite premise. |
| Stage definitions | `{α : Type w} [LinearOrder α]`, `{A B : α → C}`, `(f : ∀ i, A i ⟶ B i)`. |
| Continuity helpers | Exact extra `[SuccOrder (WithTop α)] [OrderBot (WithTop α)] [WellFoundedLT α]` section data. |
| Colimit continuous instance | Existing `[HasCoproducts.{w} C]`, with no accessibility or smallness-of-`C` addition. |
| `map_bot_top_mem`, `sigmaMap_mem` | Exact `[K.IsStableUnderCobaseChange]`, `[IsStableUnderTransfiniteComposition.{w} K]`, and `hf`. |
| Final result | Only `[HasCoproducts.{w} C]`, `K`, `[K.IsStableUnderCobaseChange]`, `[IsStableUnderTransfiniteComposition.{w} K]`, in the original order. |

The final body obtains `LinearOrder α` and `WellFoundedLT α` locally, then constructs `SuccOrder.ofLinearWellFoundedLT` and `WellFoundedLT.toOrderBot` on `WithTop α`. These do not leak into its signature and need no `Nonempty α` premise. `WithTop α : Type w`; the same `w` indexes coproducts, transfinite composition, and the conclusion. There is no `UnivLE`, bounded-cardinal input, auxiliary accessibility structure, or unbounded assumption. Cobase stability supplies `RespectsIso`; no hidden extra `RespectsIso` premise was introduced.

The source-only binder review cannot substitute for later printed signatures, especially after the `instance` keyword change.

## Q5 and the fourteen current review rules

**Q5 checked:** the file remains 227 lines, below the 1,250-line file limit and 3,000-line PR limit. Declaration/proof spans are in `DECLARATION_OBLIGATIONS.tsv`. The longest proofs are 28 lines for the component continuity instance, 26 for `colimMap_mem_of_isIso_of_ne`, 26 for `map_bot_top_mem`, and 23 for `sigmaMap_mem`; every proof is below 50 lines. There is no repeated public specialization proof.

Status-first summary required by Rule 14:

checked — Q1: no same-content prerequisite found in the recorded exact and semantic Mathlib source scope; no whole-library semantic-absence overclaim.

checked — Q2: exact target absent on requested main; canonical directory sources and every related live PR file list inspected; no declaration owner or stack found.

declined — Q3 global `HasCoproducts`: no certified removal counterexample, and it is honestly not described as necessary just to state the class.

declined — Q3 private order-stage structure: no separate minimality countermodels; all data are retained exactly and remain absent from the public signature.

checked — Q3 all other significant hypotheses: two ordinary Set countermodels distinguish cobase and transfinite stability, with explicit helper-premise checks and formulation-only inputs identified.

checked — Q4: all public/private section binders and universe parameters accounted for; no hidden auxiliary premise.

checked — Q5: all 15 declarations inventoried, every proof below 50 lines, one 227-line file below both submission limits.

1. **checked — no repeated proof.** General `colimMap`, mapped-isomorphism, bottom-to-top, and `Sigma.map` lemmas each precede their specializations. The two continuity branches are distinct order cases, not duplicate public declarations.
2. **checked — no one-rewrite public alias.** Both exported declarations contain substantive construction. #63520's one-rewriting `sigmaMap_mem` was not copied.
3. **checked — conclusions match docstrings.** The module claims exactly the coproduct implication; no Smith/model-category conclusion or converse is advertised.
4. **checked — imports are used and exact.** Transfinite stability, eventual constancy, and well-order existence are the respective direct uses; no import was added or removed. Final import redundancy/elaboration remains part of later compilation.
5. **checked — naming follows the mathematical APIs.** `colimMap`, `Sigma.map`, successor stages, and the `…OfShape`/`…TransfiniteComposition` naming orientations are retained.
6. **n/a — named data before existence.** The file has no existence theorem that hides a newly constructed model/category/factorization datum.
7. **changed — class conclusion is an instance.** Only the final declaration header changed: instance keyword/priority and binder wrapping, with identical binder order and body. No private map/isomorphism lemma became global.
8. **checked — general facts precede specializations.** In particular `isIso_map_of_eq` precedes chain use and `sigmaMap_mem` precedes the public class result.
9. **checked — no anonymous `example`.** No example was invented merely to fill the file. Q3 models stay in this report.
10. **checked — canonical namespace/home.** The file and both public declarations belong to `CategoryTheory.MorphismProperty`; no result was mislabeled as generic `CategoryTheory.Functor` API.
11. **checked — docstrings begin with claims and state the public hypotheses.** `colimMap…` begins with its conditional statement and includes colimits/other-component isomorphisms/cobase change; the final declaration states all three closure/size hypotheses. Internal successor-limit hypotheses remain documented at their private stages.
12. **n/a — parallel/dual family.** This is one requested coproduct theorem, not one member of a generated product/dual API family. Adding products would require different mathematics and violate the single-topic/source scope.
13. **checked — mathematical construction APIs and computational comments.** `ite_eq_left`, `ite_eq_right`, `IsPushout`, `PushoutCocone.IsColimit.mk`, `arrow_mk_iso_iff`, and `Functor.map_comp` are used directly. Both definitional `change` commands retain their explanatory comments. No bare `unfold`, weakened naturality, or formula replacement was introduced.
14. **checked — complete source-level Quality block.** Q1–Q5 are recorded here with honest declines; matching-pin verification is separately listed below rather than represented as complete CI.

## Dependency inventory, ownership, and no-stacking proof

The proposed contribution is exactly one new file at `TauCeti/CategoryTheory/MorphismProperty/CoproductSaturation.lean`. Its direct dependency closure outside Mathlib is empty. Because all three direct imports are Mathlib modules, no Tau Ceti PR can enter through them. The target is absent on the requested upstream main, and related live PRs add no declaration owner at that path.

Upstream `TauCeti.lean` at the task-pinned base is a nine-line root importing only `TauCeti.Algebra.Star.Jordan.Matrix`; the Lake configuration's `globs = ["TauCeti.*"]` determines build scope. Therefore no umbrella edit or second file is needed. A clean commit on `352ad0f9…`, or on a later coordinator-approved head after an explicit rebase/recheck, has no Smith, #59133, #59149, Quillen, completed-limit, or other unmerged prerequisite in its source dependency graph. No commit or rebase was made.

## Remaining warning, axiom, consumer, listing, and public-branch checklist

These are outstanding requirements, not completed checks:

1. Obtain explicit coordinator/user authorization for a matching setup. Use main `352ad0f9…`, Lean 4.38.0-rc1, and Mathlib `59eeb892…`, with independent Lake outputs and logs/hash audits. If the coordinator advances beyond that fixed base, record the exact new head and repeat the ownership/source checks; the newer `2dff457a…` head was inspected only through real APIs, not compiled. Lean 4.37 output is not acceptable compatibility evidence.
2. Elaborate the exact candidate hash `2620aca2…13131a` with warnings as errors. Specifically resolve the two computational `change` commands, terminal-cocone `fac := by simp; rfl`, all three private continuity instances, well-order synthesis, and the final low-priority named-instance declaration.
3. Audit generic instance synthesis and typeclass performance alongside the direct `T.llp`, isomorphism-specialized, intersection, and inverse-image routes. Check for loops and unexpected ambiguity. The source graph review does not execute these checks.
4. Verify downstream consumers. An explicit historical call by constant name should retain its type, but no Smith rebase/consumer was run. Do not add vacuous tuple/finite-diagram examples or duplicate isomorphism witnesses merely as packaging decoration; any verifier-only consumption test should exercise the actual generic premises.
5. List module declarations and compare with two public declarations plus the 13 private helpers. Inspect the real computed private/generated names; no public generation/elimination API is claimed. Check that no new public instance appears for a private map/isomorphism lemma.
6. Run axiom reports for both public declarations. The source contains no `sorry`, `admit`, custom `axiom`, `native_decide`, `set_option`, unsafe/typeclass workaround, metaprogramming, anonymous example, `import all`, or visibility workaround. Actual warnings and axiom output are unknown until this run; standard logical/classical axioms must be reported rather than presumed.
7. Recheck line count/hash/imports/diff and all public docstrings after any further approved edit. Then run the clean scoped verifier, not just isolated elaboration.
8. Only after approval and successful verification may the coordinator create a clean, TauCeti-only, non-stacked commit/branch. Validate the exact public ref/object and file listing through real APIs before receipt/listing. No branch, PR, issue, comment, or publication exists from this audit.

## Corrections and retained failed evidence

- Initial local `ls-tree` calls were run from this untracked member subdirectory and Git limited them to that prefix, yielding misleading empty output. This was a query-scope mistake, not a Git anomaly. The target/path checks were rerun with `-C` at the repository root.
- The recursive GitHub tree returned `truncated: true`; its omissions were rejected as absence evidence. Direct target and non-truncated directory APIs supplied the valid checks.
- A root-scoped whole-tree content `git grep` was stopped at the 25-second command limit after only its first search heading. It is not cited as a completed search. The completed evidence is the pinned-Mathlib grep log, canonical main-directory sources, and saved live PR patches.
- An initial one-line instance candidate had SHA-256 `bb0cb935d4a603286e136d77d01cb9bcdbdfb66ed151347eb10e336f72bd833c` and a 111-character final declaration line. It was superseded by moving only the existing `HasCoproducts` binder to the next line, restoring the 97-character maximum. Its exact 11-line/731-byte diff is retained as `failed-unwrapped-instance-policy.diff`, SHA-256 `4aebc044f43c6d6eef14c05f843e5dbfa5ebd09befc94315c7ee2e24cdb474c6`; this was a formatting correction, not a proof failure.
- No alternate proof rewrite was discarded. The historical file is retained verbatim beside the final two-line-header diff. Retired Quillen/completed-limit worktrees and immutable coordinator `pr/` branches were not used.

The only unresolved essential work is the explicitly identified matching-toolchain verification/publication process. No additional mathematical rewrite or hidden premise is proposed by this review.
