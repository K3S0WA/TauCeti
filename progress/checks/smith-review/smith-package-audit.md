# Smith `pr/smith` source-only packaging and consistency audit

## Verdict

The historical arithmetic is correct: the seven measured programme files contain **1,789 lines**, the largest contains **583**, and all seven are outside upstream main `cb243b0c74016b297981504d752af9e54cb37fe4`. Removing the old 153-line Recognition module and the old 32-line SmallObject WFS module from the accepted nine-file/1,974-line receipt gives exactly

```
1974 - 153 - 32 = 1789.
```

**The unchanged seven-file bundle is not currently eligible as an unstacked `pr/smith`.** Live upstream PR [#59133](https://github.com/TauCetiProject/TauCeti/pull/59133) is open and unmerged and adds the same canonical `TauCeti/CategoryTheory/Presentable/SmallObjectArgument.lean` path with the same mathematical small-object result. `Smith.lean` and `AccessibleFactorization.lean` directly require that module. Retaining the local 54-line duplicate violates Q2; deleting it on the current base leaves an unavailable dependency; depending on #59133 would be a stacked PR, which RULES.md forbids.

There are also current-rule repairs to make after the ownership issue is resolved: six anonymous `example` declarations, one invalid old-WFS import path, a repeated accessibility proof instead of specialization, and at least one bare `change` for which the file already has a definitional lemma. The historical receipt remains valid for its old pins, but it is not a new-pin receipt or a current quality pass.

No Lean, Lake, build, test, verifier, cache, dependency-update, toolchain-install, branch, PR, issue, or comment command was run. The coordinator's worktrees and progress files were not changed. The report below is based on immutable source reads and public GitHub/source reads only.

## 1. Fixed inputs and provenance

- Upstream base: `cb243b0c74016b297981504d752af9e54cb37fe4`.
- Base toolchain read from `lean-toolchain`: `leanprover/lean4:v4.38.0-rc1`.
- Base Mathlib revision read from `lake-manifest.json`: `59eeb892afd065d2c2235b764388c2ea2f47e00b`.
- Programme revision observed at the start of the audit: `a5d883caed03b6c3e5e8d7a17b15bb58ab3e806b`. The immutable blob IDs below, rather than this moving branch name, define the audited sources.
- Historical accepted source commit: `f62b7ea33356b7c3ace8ce84f9d10fed72ab8c8c`, parent `1d6a8ac64b727b6ae196f7180bc4dad2759c9ebc`.
- Canonical repair family includes `d1c2aaf52b9ba9ee5063c2a9afe0e5001f330b6c`.
- Historical receipt ID: `f62b7ea33356-20261218T210626-efkpqkgh`; old-pin report: nine modules, 1,974 additions, 248 declarations, zero axiom violations. Its log identifies Lean 4.37.0 and old Mathlib `b19a33db3379`. Nothing in this audit reruns or extends that receipt.
- Public `K3S0WA/TauCeti` `pr/smith` was checked again through the contents API and remains 404 (`No commit found for the ref pr/smith`). No branch was created.

Every proposed seven-file blob at the observed programme revision is byte-identical to the blob at `f62b7ea33356`.

## 2. Canonical measured seven-file inventory

These are hashes of the **unmodified historical sources**, not hashes of a proposed compiled or edited branch.

| File | Lines | Git blob | SHA-256 |
|---|---:|---|---|
| `TauCeti/AlgebraicTopology/ModelCategory/Smith.lean` | 401 | `016d7bdaa6542ab86e29c3407ffbdf1c41bca49e` | `0c217cdd8746b7572cc8faf5a397cccfa16b2409ba61c996cf69762a400df867` |
| `TauCeti/AlgebraicTopology/ModelCategory/SolutionSetCondition.lean` | 119 | `1267b83ca0c08009f7fe5e244d11d9cd2c3cc12d` | `aef50af7e9acc643300f1acd30cd6655af5569b55464c76514c83b918b687f86` |
| `TauCeti/CategoryTheory/MorphismProperty/Accessible.lean` | 241 | `b16bb68092d1c464b1322a2a36490817ba119777` | `3f62105ddac7ae158c0ed7e8a0ab116b3089b7e5fd202f767c5a663c9110141e` |
| `TauCeti/CategoryTheory/MorphismProperty/CoproductSaturation.lean` | 227 | `4769f87ed90ecd4ebf6d1d3b1c96acaedee4fe50` | `bbd7fafddaabc904cb3dce9fe1369151e59eb2f9dc5d6262a75cb0b29d5dfce4` |
| `TauCeti/CategoryTheory/Presentable/AccessibleColimits.lean` | 164 | `ed88bd15a9aec45def47c2f2b1f957cfb538d288` | `4c1c37ffb2cde1189855204b873b3ec04c4fc0f717ce724183e6621b62824e04` |
| `TauCeti/CategoryTheory/Presentable/SmallObjectArgument.lean` | 54 | `b7e887617c6e2a23191da6ab913a95507197cee8` | `fe91d07207d4f28d6985a2ec41c67b5c6d8fa85ddb7ed1e34d8be5a228817b42` |
| `TauCeti/CategoryTheory/SmallObject/AccessibleFactorization.lean` | 583 | `6d428be15088f5ad7c6011a9e3db60f604826e90` | `7232cae779888e29a468309789d7512d46a0fa106939957856d8cc1180f48e4c` |
| **Total** | **1,789** | | |

The two excluded historical files are:

| Excluded file | Old lines/blob | New-base owner/status |
|---|---|---|
| `TauCeti/AlgebraicTopology/ModelCategory/Recognition.lean` | 153; `c9e8b6c6f45161459c866163fe776a99d7b98c2f` | Already upstream. At the new base it is 150 lines, blob `2137b88c45192e3467ee1a85343ce602eef8bc59`, SHA-256 `b1d6cc4e66c658297a615f66db28553cddee11e5c79952f535163383ffe98e53`. The old-to-upstream diff changes the WFS import to its upstream path and removes documentation/a blank line; declarations are unchanged. Never add a copy to the PR. |
| `TauCeti/CategoryTheory/SmallObject/WeakFactorizationSystem.lean` | 32; `2b2349c730647e957843075569056f4ff13893e6` | Old path absent at base. The declaration already lives at `TauCeti/CategoryTheory/MorphismProperty/WeakFactorizationSystem.lean`, blob `99b37f4f12318b653921cda5743d77300dd58bea`, SHA-256 `bfdf5fb1877ed7e5989b98387e3f50d1171a530097d1bfedc014e12307c91e26`. |

The old and upstream `isWeakFactorizationSystem_llp_rlp` declarations have the same fully qualified name, binders, `[HasFactorization T.rlp.llp T.rlp]` hypothesis, result, and proof term `{ rlp := rlp_llp_rlp T, llp := rfl }`. Their differences are module location, module documentation, and removal of the unused universe `w`. Thus the old file is genuinely consumed, not a declaration that needs migration.

Baseline size checks pass: seven files below 1,250 lines each, total below 3,000, and all measured changes are under `TauCeti/`. These checks must be recomputed after the edits below.

## 3. Hard live-ownership blocker: #59133

### Current public evidence

At PR head `1ace9c7a7bc28a7ad3fe4353c531f35575b966ac`, the [current #59133 file list](https://api.github.com/repos/TauCetiProject/TauCeti/pulls/59133/files?per_page=100) marks this exact path as added, with 40 lines:

`TauCeti/CategoryTheory/Presentable/SmallObjectArgument.lean`

Its [complete public source](https://raw.githubusercontent.com/TauCetiProject/TauCeti/1ace9c7a7bc28a7ad3fe4353c531f35575b966ac/TauCeti/CategoryTheory/Presentable/SmallObjectArgument.lean) declares:

```lean
instance hasSmallObjectArgument_of_isSmall {C : Type u} [Category.{v} C]
    [IsLocallyPresentable.{w} C] (T : MorphismProperty C) [IsSmall.{w} T] :
    HasSmallObjectArgument.{w} T
```

The local dependency-test file instead declares:

```lean
theorem hasSmallObjectArgument_of_isLocallyPresentable [IsLocallyPresentable.{w} C]
    (I : MorphismProperty C) [I.IsSmall.{w}] : HasSmallObjectArgument.{w} I
```

These are the same hypothesis/conclusion statement up to the binder name and theorem-versus-instance declaration. Different names and an independently written proof do not make it a different contribution. The PR version also has the appropriate declaration form for a class conclusion under §6.7; the local `theorem` should not be promoted as a second global instance or retained under a compatibility alias.

This check is material because main-wide absence does not prove open-PR availability. The local source comment `Local dependency-test duplicate; not for submission.` is accurate lineage, **not stale documentation to delete**. `progress/QUESTIONS.md`, `REPORT_STAGE_1.md`, and `progress/LOG.md` independently record the same exclusion. The live PR has changed to an Ω-spectra topic, but its current patch still adds the generic module, so its changed title does not remove the conflict.

### Consequences and clean route

- **Current seven-file package: blocked.** No renaming, local hiding, copied proof, or arbitrary restatement resolves this without violating the ownership/no-duplication rules.
- **After #59133 is merged into the actual rebase base:** do not include the local 54-line file. Keep imports of `TauCeti.CategoryTheory.Presentable.SmallObjectArgument` pointed at the upstream module and replace calls to `hasSmallObjectArgument_of_isLocallyPresentable I` by the upstream `hasSmallObjectArgument_of_isSmall I`, or by checked typeclass inference where appropriate. Do not add a compatibility wrapper.
- The mechanical post-merge joint accounting is six historical files and `1789 - 54 = 1735` lines. The upstream 40-line file is not a new PR modification.
- The actual merged base must be re-audited and pinned afresh; this is conditional arithmetic, not a claim about a currently available commit or about compatibility of #59133's old-pin proof with the new pin.

## 4. Exact internal dependency and no-stacking audit

`P` means a proposed new file and `U` means a file already at the fixed upstream base.

```text
P Smith
  -> U Recognition
  -> P SolutionSetCondition
  -> P CoproductSaturation
  -> U Presentable/LocallyPresentable
  -> P Presentable/SmallObjectArgument        [currently blocked by open #59133]

P Accessible
  -> P SmallObject/AccessibleFactorization
  -> U MorphismProperty/WeakFactorizationSystem
     (after replacing the now-invalid SmallObject/WFS import)

P SmallObject/AccessibleFactorization
  -> P Presentable/SmallObjectArgument        [currently blocked by open #59133]
  -> P Presentable/AccessibleColimits

P SolutionSetCondition, P CoproductSaturation,
P Presentable/AccessibleColimits:
  no proposed-TauCeti imports.

U Recognition -> U MorphismProperty/WeakFactorizationSystem
U Presentable/LocallyPresentable -> U Functor/KanExtension/Dense
```

The complete TauCeti-only upstream closure needed by Recognition, the upstream WFS helper, and LocallyPresentable is four modules:

| Upstream module | Lines | Blob |
|---|---:|---|
| `TauCeti/AlgebraicTopology/ModelCategory/Recognition.lean` | 150 | `2137b88c45192e3467ee1a85343ce602eef8bc59` |
| `TauCeti/CategoryTheory/MorphismProperty/WeakFactorizationSystem.lean` | 32 | `99b37f4f12318b653921cda5743d77300dd58bea` |
| `TauCeti/CategoryTheory/Presentable/LocallyPresentable.lean` | 65 | `ab7a8aa270fc3847bd92344a8e627923859ea0b0` |
| `TauCeti/CategoryTheory/Functor/KanExtension/Dense.lean` | 125 | `cb27aee9fbda0ae7ceabd9e647e9627da097bdd0` |

The latter two programme blobs equal the base blobs. There is no additional missing Lattice/Kan/ordinal TauCeti prerequisite in this closure: all non-Mathlib imports resolve in those four modules and Mathlib supplies the remaining ordinal/transfinite/lattice APIs.

### Scope distinction: seven proposed files are not seven Smith proof dependencies

`Smith.lean` does **not** import `MorphismProperty/Accessible.lean` or `SmallObject/AccessibleFactorization.lean`. The accessible-WFS files are companions in the accepted joint source batch, not dependencies of Smith's proof. Once #59133 is merged, the clean independent packagings are:

| Conditional package from a base containing #59133 | New files | Baseline lines |
|---|---|---:|
| Smith-only | `Smith`, `SolutionSetCondition`, `CoproductSaturation` | **747** |
| Accessible-WFS companion | `Accessible`, `AccessibleColimits`, `AccessibleFactorization` | **988** |
| Joint historical scope | both groups above | **1,735** |

The two groups share only the then-upstream small-object module, so after that merge they can be independent rather than stacked on each other. The split also respects the roadmap intention's “one per section, as small standalone PRs” more faithfully than calling all seven files Smith prerequisites. If a joint PR is intentionally retained instead, its dual Smith/accessible-WFS scope requires an explicit lineage rationale; it must not be described as a dependency-minimal Smith PR.

## 5. Exact direct imports and new-pin path evidence

### Candidate files

```text
Smith.lean
  Mathlib.CategoryTheory.Comma.LocallySmall
  Mathlib.CategoryTheory.Presentable.Type
  TauCeti.AlgebraicTopology.ModelCategory.Recognition
  TauCeti.AlgebraicTopology.ModelCategory.SolutionSetCondition
  TauCeti.CategoryTheory.MorphismProperty.CoproductSaturation
  TauCeti.CategoryTheory.Presentable.LocallyPresentable
  TauCeti.CategoryTheory.Presentable.SmallObjectArgument

SolutionSetCondition.lean
  Mathlib.CategoryTheory.MorphismProperty.IsSmall
  Mathlib.CategoryTheory.Presentable.SolutionSetCondition

Accessible.lean
  Mathlib.CategoryTheory.Presentable.Comma
  Mathlib.CategoryTheory.Presentable.Type
  TauCeti.CategoryTheory.SmallObject.AccessibleFactorization
  TauCeti.CategoryTheory.SmallObject.WeakFactorizationSystem  [absent at base; retarget]

CoproductSaturation.lean
  Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
  Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
  Mathlib.SetTheory.Cardinal.Order

AccessibleColimits.lean
  Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
  Mathlib.CategoryTheory.Limits.Fubini
  Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

Presentable/SmallObjectArgument.lean
  Mathlib.CategoryTheory.Presentable.LocallyPresentable
  Mathlib.CategoryTheory.SmallObject.Basic

SmallObject/AccessibleFactorization.lean
  TauCeti.CategoryTheory.Presentable.SmallObjectArgument
  Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
  Mathlib.CategoryTheory.Presentable.Comma
  Mathlib.CategoryTheory.Presentable.Type
  Mathlib.CategoryTheory.Comma.LocallySmall
  Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
  Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
  TauCeti.CategoryTheory.Presentable.AccessibleColimits
  Mathlib.CategoryTheory.Presentable.Finite
  Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
  Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
  Mathlib.CategoryTheory.Limits.Preserves.Ulift
```

The only required replacement among these TauCeti imports, independent of the #59133 ownership blocker, is:

```lean
public import TauCeti.CategoryTheory.MorphismProperty.WeakFactorizationSystem
```

in `Accessible.lean`. The existing call `isWeakFactorizationSystem_llp_rlp I` then uses the upstream declaration. Recognition already has the correct upstream import at the new base. No extra import should be introduced merely to bypass API drift.

All **18** distinct direct Mathlib imports above, plus the direct `Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem` and `Mathlib.AlgebraicTopology.ModelCategory.Basic` imports of the two upstream modules (**20 total**), were fetched by exact raw URL at commit `59eeb892afd065d2c2235b764388c2ea2f47e00b`; every one returned HTTP 200 source text. The raw URL form checked was:

```text
https://raw.githubusercontent.com/leanprover-community/mathlib4/59eeb892afd065d2c2235b764388c2ea2f47e00b/<module/path>.lean
```

The list includes `Presentable/Type`, `MorphismProperty/IsSmall`, `Presentable/SolutionSetCondition`, `Presentable/Comma`, `MorphismProperty/TransfiniteComposition`, `Limits/Constructions/EventuallyConstant`, `SetTheory/Cardinal/Order`, `Presentable/SharplyLT/Lemmas`, `Limits/Fubini`, `Limits/Preserves/FunctorCategory`, `Presentable/LocallyPresentable`, `SmallObject/Basic`, the two functor-category shape modules, `Presentable/Finite`, `Limits/Preserves/SigmaConst`, `Limits/Preserves/Ulift`, and `Comma/LocallySmall` (with the obvious prefix `Mathlib/CategoryTheory/`).

Import-path existence is not an assertion that every declaration elaborates unchanged, and no redundant import was removed without compilation. §6.4 makes the eventual compile check mandatory for import removals.

The new Mathlib source has no file containing both `IsLocallyPresentable` and `HasSmallObjectArgument`; `SmallObject/Basic.lean` supplies the generic class and lifting/factorization API, not the local-presentability theorem. This does not clear #59133: its added file is precisely the missing TauCeti bridge.

## 6. `SolutionSetConditionAt` visibility: no `import all` workaround

The defining file has `module`, `public section`, and an ordinary unannotated public `def SolutionSetConditionAt`; it does not expose the body with `@[expose]`. Ordinary downstream imports therefore should use the mathematical API rather than unfold the definition.

That API is present:

- `SolutionSetConditionAt.of` is the public constructor.
- `SolutionSetConditionAt.exists_solutionSet` extracts the small solution set and its factorization property.
- `SolutionSetConditionAt.anti` supplies source antitonicity.

Every downstream Smith construction of a chosen solution set reads through `hW.exists_solutionSet`; its concrete witness uses `.of`. There is no downstream `change`, `unfold`, or reduction of the `SolutionSetConditionAt` body, and **none of the seven files has `import all`**. The old-pin accepted implementation therefore supplies source and historical receipt evidence that the public API removed the former downstream `import all` requirement. The private-body limitation remains: a new client demanding definitional unfolding still must change the client to use this API, not hide an `import all` or change visibility. Ordinary-import replay at the new pins remains a required future check, not a claim made here.

## 7. Mathematical statement and API preservation checklist

The central source theorem is retained exactly:

```lean
theorem exists_modelCategory_of_smith [IsLocallyPresentable.{w} C]
    (W I : MorphismProperty C) [I.IsSmall.{w}]
    [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts]
    (hI : I.rlp ≤ W)
    [(I.rlp.llp ⊓ W).IsStableUnderCobaseChange]
    [(I.rlp.llp ⊓ W).IsStableUnderTransfiniteComposition.{w}]
    (hW : SolutionSetConditionAt.{w} W I) :
    ∃ M : ModelCategory C,
      @weakEquivalences _ _ M.categoryWithWeakEquivalences = W ∧
      @cofibrations _ _ M.categoryWithCofibrations = I.rlp.llp ∧
      ∃ J : MorphismProperty C, J.IsSmall.{w} ∧ J.rlp.llp = I.rlp.llp ⊓ W
```

Packaging must preserve all of the following:

- the exact `hI : I.rlp ≤ W` carrier and quantifier scope, not an `I ≤ W` replacement;
- the two displayed closure instances on `K = I.rlp.llp ⊓ W`, and the `w`-small transfinite shapes;
- `hW : SolutionSetConditionAt.{w} W I`; no assertion that SSC alone makes `W` accessible;
- coproduct closure derived internally by `isStableUnderCoproducts_of_isStableUnderTransfiniteComposition`, with **no added** `[IsStableUnderCoproducts K]` premise;
- the genuine `ModelCategory C` result and small `J` satisfying `J.rlp.llp = K`, not an existence-only unbundled replacement;
- the named `@[instance_reducible] noncomputable def smithModelCategory` and all five equations: weak equivalences `W`, cofibrations `I.rlp.llp`, fibrations `K.rlp`, trivial cofibrations `K`, trivial fibrations `I.rlp`;
- the conservative-density and accessible-retract argument as implemented, without a retraction/density reduction, an HTT cardinality shortcut, a partial-coproduct chain, or a conditional helper presented as the target;
- the existing concrete `Type`, empty-to-unit, `Bool`/unit-arrow, and discrete two-object witnesses and their stated limitations.

No theorem-statement strengthening or new mathematical premise is justified by the packaging findings. Replacing the small-object proof owner and WFS import owner changes lineage, not the Smith hypotheses or conclusion.

## 8. Current RULES §6 repairs and checks

These are source-review actions for a future branch, not edits made or compilation claims.

1. **Resolve #59133 before any submission (Q2/no stacking).** Exclude the local dependency-test file and consume the upstream one only after it is on the actual base.
2. **Retarget `Accessible.lean` to the upstream WFS path (Q1/Q2).** Keep one declaration owner and the same call. Do not recreate old SmallObject/WFS or add an alias.
3. **Eliminate all six anonymous examples (§6.9), while preserving witnesses:**
   - `Smith.lean:72`: name the discrete `Fin 2` density witness.
   - `Smith.lean:379`: name the concrete `Type` Smith existence witness with weak equivalences `⊤`.
   - `SolutionSetCondition.lean:115`: name the discrete two-object SSC witness.
   - `Accessible.lean:192`: delete this anonymous specialization only because the same concrete `Type 0` result is already exposed later as `isAccessibleWFS_type_zero`; keep that named witness and the `Bool` factorization API.
   - `AccessibleFactorization.lean:572,576`: name the two empty-to-unit non-vacuity theorems (accessibility and filtered-colimit preservation). Do not drop the original `emptyToUnitMorphismProperty` or its local smallness/presentability setup.
4. **Specialize instead of reproving (§6.1/§6.8).** In `AccessibleFactorization.lean:507–524`, once the regularity/accessibility/endpoint-presentability local instances are installed, prove `exists_isCardinalAccessible_llp_rlpFactorizationData_Z` by applying the existing `llp_rlpFactorizationData_Z_isCardinalAccessible` at `κ'`, rather than repeating the `change` and `isCardinalAccessible_iterationCompLeft` proof. Preserve the distinction between the chosen `I.smallObjectκ` and the accessibility cardinal `κ'`.
5. **Use real definitional API lemmas (§6.13).** `Accessible.lean:178–182` already proves `isomorphismsTopFactorizationData_Z`; use it to rewrite before inferring accessibility instead of relying on `change` plus a comment. Audit the other `change` sites (`CoproductSaturation:200,209`, `AccessibleFactorization:374,480,522`) against actual `_def`/`_eq`/`_iff` lemmas. A comment alone is not the requested fix where such an API exists. Conversely, the named `rfl` projection lemmas for `Bool` and square coproducts are genuine definitional lemmas and should not be discarded as “bare rfl proofs.”
6. **Canonical functor placement (§6.10).** The `Functor.colimit*` declarations in `AccessibleColimits.lean` currently elaborate under `CategoryTheory.SmallObject.Functor`, because the file is inside `namespace CategoryTheory.SmallObject`. Their generic/dot-notation home is `CategoryTheory.Functor`; move the namespace placement without changing statements and update real call sites. Do not create wrappers at both names.
7. **Class conclusions and instances (§6.7).** Do not turn the excluded local small-object theorem into a rival global instance. The #59133 upstream declaration is already an instance. Review the genuine new colimit instances for overlaps/safety after the final pin is available; no invented dispatch instance is part of this audit.
8. **Dual coverage (§6.12).** Keep the existing left/right and trivial-cofibration/trivial-fibration class APIs. A product-closure dual of coproduct saturation would require dual cobase/transfinite hypotheses and is not part of Smith's stated target; document that scope rather than adding a disguised stronger theorem. The concrete Bool checks are non-vacuity witnesses, not a claim of exhaustive dual coverage.
9. **No silent import cleanup (§6.4).** Apart from the two ownership replacements above, leave imports pending until removal can be compiled at the actual merged pin.
10. **Recheck size and topic scope.** Recompute all line totals after edits and choose the Smith-only, accessible-only, or explicitly justified joint package. Keep one mathematical topic per target commit.

A strict source scan found no `sorry`, executable `admit`, custom `axiom`, `native_decide`, `set_option`, `nolint`, or `import all` in the seven files. The word “admit” in the AccessibleColimits documentation (“admit one regular cardinal”) is prose, not a proof hole. No metaprogramming or visibility change is proposed.

## 9. Ownership and duplicate evidence

### One owner per shared helper

| Helper/API | Sole intended owner |
|---|---|
| Model-category recognition and the two retract-argument lemmas | Upstream `ModelCategory/Recognition.lean` |
| `isWeakFactorizationSystem_llp_rlp` | Upstream `MorphismProperty/WeakFactorizationSystem.lean` |
| Small object argument for small families in locally presentable categories | **Open #59133's** `Presentable/SmallObjectArgument.lean`; currently unavailable on base, later upstream owner |
| `SolutionSetConditionAt`, `.of`, `.exists_solutionSet`, `.anti` | Proposed `ModelCategory/SolutionSetCondition.lean` |
| One-summand colimit pushout and coproduct closure from transfinite closure | Proposed `MorphismProperty/CoproductSaturation.lean` |
| `IsDenseBetween`, dense small-family construction, named Smith model category and class equations | Proposed `ModelCategory/Smith.lean` |
| Pointwise-colimit accessibility and uniform presentability helpers | Proposed `Presentable/AccessibleColimits.lean` |
| Named `llpRlpFactorizationData` and accessibility lemmas | Proposed `SmallObject/AccessibleFactorization.lean` |
| `IsAccessibleWFS`, small-family accessible WFS, concrete identity-left/Type witnesses | Proposed `MorphismProperty/Accessible.lean` |

An exact-token ownership scan was run against source archives, not against blank local grep output:

- Mathlib at `59eeb892`: 24,682,218-byte archive, 9,425 `.lean` files scanned.
- TauCeti at `cb243b0c`: 221,283,897-byte archive, 77,261 `.lean` files scanned.
- Twenty-three distinctive identifiers covering Smith, density, SSC, accessible WFS, coproduct saturation, pointwise colimits, small-object factorization, and empty-to-unit witnesses had zero occurrences in either archive.
- `isWeakFactorizationSystem_llp_rlp` had the expected four main occurrences: its declaration and documentation in upstream WFS, and two uses in upstream Recognition.

This is exact-name collision evidence, not a proof that no differently named wrapper has the same mathematics and not an open-PR scan. In particular, it did not and could not clear #59133. The supplied live checks at `2026-12-20T12:18:02Z` found no open PR matching `exists_modelCategory_of_smith`, `CoproductSaturation`, or `SmallObject/WeakFactorizationSystem`, and only programme-owned intention #7256 for ModelCategoryTheory. #59133 is an additional actual-PR conflict discovered by reading its current patch. Refresh the entire open-PR duplicate review immediately before any future branch listing.

## 10. Proposed Q1–Q5 quality block

This is an **audit-stage block**, not a completed final PR quality pass. The two explicit Q3 counterexamples below show why dropping premises fails; they are not counterexamples to the correctly stated Smith theorem.

- **Q1 declined** — Exact-name scans found no candidate identifiers in new-pin Mathlib, and upstream owns Recognition/WFS, but differently named mathematical equivalents and all generic new instances still need final review. No semantic “no duplicates” pass is claimed.
- **Q2 declined** — Live open #59133 adds the same small-object path and result and is a hard duplicate/no-stacking blocker. Main and supplied open-PR searches are recorded above, but no listing is eligible until #59133 is resolved and searches are refreshed.
- **Q3 declined** — Keep every target hypothesis. Two real counterexamples are below. No counterexample was established for dropping local presentability, smallness of `I`, retract stability, SSC, or either closure hypothesis; necessity of those premises remains open in this pass. It would be invalid to write only “the conclusion implies this premise.” `Category C` and the morphism-property carriers are needed to state the theorem.
- **Q4 declined** — The historical old-pin scoped lint was clean and Smith explicitly uses `include hI hJ hd`, but no new-pin section-variable linter was run. Recheck after namespace/import/proof edits; do not hide a coproduct-stability or accessibility premise in section variables.
- **Q5 declined** — A conservative syntactic scan of the seven unmodified blobs found no matched declaration span over 50 lines (largest upper bound 37 lines), but this is not a final declaration-aware review after drift. Recount the actual final proofs, especially the coproduct and accessibility constructions; split rather than suppressing diagnostics.

### Q3 counterexample 1: two-out-of-three cannot be dropped

Work in `Type`, with `I` the singleton family containing `i : ∅ ⟶ 1`. Then `I.rlp` is the class of surjections (with the usual empty-type boundary cases) and `I.rlp.llp` is the class of injections. Let `W = I.rlp`, the surjections.

- `I` is small and `hI : I.rlp ≤ W` holds by equality.
- Surjections are stable under arrow retracts in `Type`.
- `K = I.rlp.llp ⊓ W` is the class of bijections, hence is stable under cobase change and transfinite composition.
- SSC holds at `I` using the singleton solution set `{id_1}`. A square from `i` to a surjection `f : X → Y` chooses a point `y : Y`; choose `x : X` with `f x = y`. Factor the square through `id_1`, using `i` for its source, the chosen point for `1 → X`, and `y` for `1 → Y`.

But two-out-of-three fails: let `q : 1 → 2` be a non-surjective inclusion and `r : 2 → 1` the unique surjection. Then `r` and `q ≫ r = id_1` belong to `W`, while `q` does not. Consequently `W` cannot be the weak-equivalence class of any model category, even though all the other premises above hold.

### Q3 counterexample 2: `hI : I.rlp ≤ W` cannot be dropped

Again work in `Type`, but take `I = ∅` and `W =` isomorphisms. Then:

- `I` is small and SSC is vacuous at `I`.
- `I.rlp = ⊤`, while `I.rlp.llp =` isomorphisms.
- `W` has two-out-of-three and retract stability, and `K = I.rlp.llp ⊓ W =` isomorphisms has both closure properties.
- `hI` fails because `I.rlp = ⊤` contains non-isomorphisms not in `W`.

No model category with cofibrations `I.rlp.llp =` isomorphisms and weak equivalences `W =` isomorphisms can exist on `Type`. The cofibration/trivial-fibration factorization axiom would express every morphism as a composite of two isomorphisms, forcing every map—including a nonidentity constant self-map of a two-element type—to be an isomorphism. The existentially requested small `J` does not avoid this contradiction.

These examples justify retaining the two named hypotheses without claiming minimality of the remaining ones.

## 11. Remaining steps, in dependency order

1. **Stop at the ownership blocker for now.** Do not create or list `pr/smith` on the current fixed base, and do not modify #59133 or coordinate through comments here.
2. When #59133 is merged, start from the then-newest main, verify its actual Lean/Mathlib pins and its final small-object source, and repeat the direct-import and open-PR ownership checks. Use the 747-line Smith-only package as the dependency-minimal default; treat the 988-line accessibility package as independent, or explicitly justify the 1,735-line joint scope.
3. Apply only the source-justified drift: upstream WFS import, upstream small-object declaration consumption, named witnesses instead of anonymous examples, specialization of the duplicated accessibility proof, canonical namespace placement, and API-lemma replacements for definitional unfolding. Rehash every edited source and recompute line counts; the hashes in §2 describe only the baseline.
4. Re-audit exact target statements and five Smith class equations after the edits. Do not add coproduct stability, accessibility of `W`, hidden instance premises, or compatibility aliases.
5. Before any future direct Lean/replay/verifier invocation, the coordinator must install the matching toolchain/setup and ensure at least **60 GiB actual free space** (aim for 100 GiB after cleanup). Only then run the scoped, committed, TauCeti-only new-pin checks, including ordinary-import visibility, unused imports/section variables, final Q5 lengths, and permitted-axiom reports. Retain exact failures.
6. Produce a fresh receipt and final Q1–Q5 block only after those checks. Do not cite this source-only audit as compilation, verification, CI, a published branch, or a submitted PR.
