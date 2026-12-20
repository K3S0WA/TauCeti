# m2 slice integration report

## Scope and source of truth

Base: `54d9c065e3226fc4cc60248571f1b9e342a422e4`, target
`TauCeti/AlgebraicTopology/ModelCategory/Quillen.lean` (387 lines).
The extracted base has SHA-256
`8876ad6b37317c2d13fb8f01b1102119d05ff110071c8be006a8801d50ec342c`.

m2 owns only the text from `/-! ## Quillen adjunctions on slice categories -/` to EOF.
Do not replace the non-slice prefix from m1 with the prefix in m2's isolation candidate.

## Proposed artifacts

* `Quillen.slices.patch`: slice-only patch against the exact target path; applies cleanly to the
  coordinator's currently untouched worktree. SHA-256
  `0d21a7cb8cef3b3a01e7efc6280f3fbe878ef43549294ec1dca7f2d63fd19935`.
* `Quillen.slices.candidate.lean`: complete isolated test source, including the unchanged base
  prefix and m2's slice tail. SHA-256
  `c161395fbca25d7204331a1422f1e895b513b136e5976438d4592b5fe9ab2388`.
  456 lines; the patch is +106/-37 and adds no imports.
* `SliceInstanceChecks.lean`: isolated source plus twelve synthesis examples and axiom audits.
  SHA-256 `45c9a37496aa2295fe42eef5df214e897e66d5b70143820b51a2202dca8e85d3`.
* `Quillen.integrated.candidate.lean` and `IntegratedInstanceChecks.lean`: merge-check-only files
  using m1 `.scratch/Quillen.m1.lean` at SHA-256
  `127372410f30583edfdbfcb60a9d76d8250ccea6c97a91f2c17e11c0c4a78897` and m2's final tail.
  Their SHA-256 values are respectively
  `58cab62baf46ec81117484886c19d689ac8e1aaec7a69ce0973a271a2967641f` and
  `3de04d620b61461b0733a2aba8355eac50580caf2d0caf2720a58058435f51f6`.
  The first is 513 lines. These are evidence for the disjoint merge, not a substitute for the
  coordinator's final global-document edit.

## Changed declarations

Converted from lemmas to instances, retaining their conclusions and using instance-implicit
Quillen premises where applicable:

1. `HomotopicalAlgebra.IsLeftQuillen.overPost`
2. `HomotopicalAlgebra.IsLeftQuillen.underPost`
3. `HomotopicalAlgebra.IsRightQuillen.overPost`
4. `HomotopicalAlgebra.IsRightQuillen.underPost`
5. `CategoryTheory.Adjunction.isQuillen_overPostAdjunctionRight`
6. `CategoryTheory.Adjunction.isQuillen_underPostAdjunctionLeft`
7. `CategoryTheory.Under.isRightQuillen_map`
8. `CategoryTheory.Under.isQuillen_mapPushoutAdj`

New required instances:

9. `CategoryTheory.Adjunction.isQuillen_overPostAdjunctionLeft`
10. `CategoryTheory.Adjunction.isQuillen_underPostAdjunctionRight`
11. `CategoryTheory.Over.isLeftQuillen_map`
12. `CategoryTheory.Over.isQuillen_mapPullbackAdj`

The four post-adjunction closures use, respectively, right `Over.post G`, left `Over.post F`,
left `Under.post F`, and right `Under.post G`. The map-adjunction closures derive from the
corresponding map-functor instances. No underdetermined global projection instance was added:
`Adjunction.isLeftQuillen` and `Adjunction.isRightQuillen` remain explicit lemmas in the merged
code. All twelve targets succeed with `inferInstance` in the combined m1+m2 source.

## Concrete proof APIs checked at the pin

The slice proofs use `cofibrations_over_def`, `cofibrations_under_def`, `fibrations_over_def`,
`fibrations_under_def`, `trivialCofibrations_over_eq`, `trivialCofibrations_under_eq`,
`trivialFibrations_over_eq`, `trivialFibrations_under_eq`, and
`MorphismProperty.over_iff`/`under_iff`. Functor projections use `Over.post_map` with
`Over.homMk_left`, `Under.post_map` with `Under.homMk_right`, and
`Over.map_map_left`/`Under.map_map_right`. There is no `change` in the slice region.

False start retained in `slices-v1.check.log`: guessed names `Over.post_map_left` and
`Under.post_map_right` do not exist at this pin (exit 1). `ApiInspect.lean`/`api.check.log`
confirmed the actual generated declarations (exit 0), and the corrected source contains no
warnings.

## Exact checks run

The existing root manifest is byte-identical to the target manifest; its Mathlib checkout is
`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, and `lean-toolchain` is `leanprover/lean4:v4.37.0`.
All Lean invocations used the pinned wrapper against those existing artifacts, never system Lean:

```text
python3 "$ROOT/.skill/tauceti-contribute/scripts/tauceti.py" --repo "$ROOT" lake env lean "$PWD/<file>"
```

* `Quillen.base.lean`: exit 0 (`baseline.check.log`).
* Corrected final `Quillen.slices.candidate.lean`: exit 0, no diagnostics
  (`slices-final.check.log`).
* Final `SliceInstanceChecks.lean`: exit 0 (`instance-checks-final.check.log`).
* Combined m1+m2 `IntegratedInstanceChecks.lean`: exit 0
  (`integrated-checks.check.log`). This checks interactions with m1's identity/composite/opposite
  instances as well as all twelve slice synthesis targets.
* `#print axioms` on each of the twelve declarations: only `propext`, `Classical.choice`, and
  `Quot.sound` in both final synthesis-check runs.
* `git -C "$WT" apply --check "$PWD/Quillen.slices.patch"`: exit 0
  (`patch-apply.check.log`), with no write to the coordinator worktree.
* A `df -h` record precedes every Lean run (`*.df.log`); each showed 96 GiB free on `/`.

These are focused elaborations, not a full build or verifier receipt. No independent aligned
worktree was needed because the candidate is a standalone source importing only Mathlib and the
existing dependency source/artifacts exactly match the requested old pin. No caches were linked,
deleted, or rebuilt, and `.olean.server` was untouched.

## Coordinator remainder

1. Merge the m1 prefix and the m2 slice patch, then update the module documentation globally.
   Suggested replacement for its last two sentences:

   ```text
   Identity and composite Quillen adjunctions are Quillen, as are their opposites and the
   adjunctions obtained by postcomposition on over and under categories.

   Separately, for a morphism `x : X ⟶ X'`, postcomposition with `x` and pullback along `x` form
   a Quillen adjunction between over categories. For under categories, pushout along `x` is left
   adjoint to precomposition with `x` (`Under.map x`), and this change-of-base adjunction is
   Quillen. The latter uses pushout along `x`; it is not composition of adjunctions.
   ```

2. Compile the actual integrated target after that global-document edit. On the committed
   TauCeti-only tree run the full verifier and produce Q1--Q5. No full verifier, receipt, commit,
   PR, issue, comment, or push was performed by m2.
3. Pinned `git grep` found every listed old declaration used only in the target file and found no
   other TauCeti import of `AlgebraicTopology.ModelCategory.Quillen`; no other call-site edit is
   indicated.
