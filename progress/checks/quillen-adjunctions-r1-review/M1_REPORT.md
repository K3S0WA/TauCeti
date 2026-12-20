# m1: non-slice Quillen review revision

Target for coordinator integration: `TauCeti/AlgebraicTopology/ModelCategory/Quillen.lean` at base `54d9c065e3226fc4cc60248571f1b9e342a422e4` (Lean 4.37.0, Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`). All edits are confined to this member directory. No coordinator/root checkout or old PR branch was edited.

## Proposed sources and hashes

- Base reference: `.ultramath/smxvqw3u7/m1/.scratch/Quillen.base.lean`, SHA-256 `8876ad6b37317c2d13fb8f01b1102119d05ff110071c8be006a8801d50ec342c` (387 lines).
- Full non-slice candidate: `.ultramath/smxvqw3u7/m1/Quillen.m1.lean`, SHA-256 `127372410f30583edfdbfcb60a9d76d8250ccea6c97a91f2c17e11c0c4a78897` (444 lines; 149 additions/92 deletions versus base). Its slice tail is byte-identical to the base; it is not the final two-member integration.
- Patch against base: `.ultramath/smxvqw3u7/m1/Quillen.m1.diff`, SHA-256 `542f1495b51c4c8f55164840c7adb64be94658cd950fdf4f4684dc73270c6a4a`.
- Scratch-only downstream test source: `.ultramath/smxvqw3u7/m1/Quillen.m1.tests.lean`, SHA-256 `5665efd9bb8fb63e11b182c03ec702cca9801772e5f486b86890da4a940a8b8b` (508 lines). This is the candidate plus `#check`, `#synth`, and ten ordinary proof examples; it is not for integration.
- Compatibility preview: `.ultramath/smxvqw3u7/m1/Quillen.integration-preview.lean`, SHA-256 `58cab62baf46ec81117484886c19d689ac8e1aaec7a69ce0973a271a2967641f` (513 lines; 255 additions/129 deletions versus base). This byte-exactly joins the m1 head to the m2 slice tail read at SHA-256 `c161395fbca25d7204331a1422f1e895b513b136e5976438d4592b5fe9ab2388`. It verified coexistence at that snapshot only; use m2's final source for integration.

The three delivered Lean files compare byte-for-byte equal to the tested `.scratch` copies.

## Changed declarations

### New

- `HomotopicalAlgebra.IsLeftQuillen.map_weakEquivalence` and `HomotopicalAlgebra.IsRightQuillen.map_weakEquivalence`: instances with the requested cofibration/fibration and weak-equivalence premises.
- `CategoryTheory.Adjunction.le_inverseImage_iff_of_wfs`: the single generic lemma `L ≤ L'.inverseImage F ↔ R' ≤ R.inverseImage G`, with only category and two `IsWeakFactorizationSystem` premises (confirmed by `#check`). It uses `rlp_eq_of_wfs`, `llp_eq_of_wfs`, and `Adjunction.hasLiftingProperty_iff`.
- `HomotopicalAlgebra.IsLeftQuillen.id`, `.comp`, `.op` and `HomotopicalAlgebra.IsRightQuillen.id`, `.comp`, `.op`.

### Converted to instances

- `HomotopicalAlgebra.IsLeftQuillen.map_cofibration` and `HomotopicalAlgebra.IsRightQuillen.map_fibration` (statements and binders otherwise retained).
- `CategoryTheory.Adjunction.isQuillen_id`, `CategoryTheory.Adjunction.IsQuillen.comp`, and `CategoryTheory.Adjunction.IsQuillen.op`. Composite/opposite hypotheses are now instance-implicit as requested. Their proofs go through the new functor instances and the existing legitimate `CategoryTheory.Adjunction.instIsQuillen`; no duplicate preservation proof remains.
- `CategoryTheory.Adjunction.instIsQuillen` itself is unchanged mathematically and now has the requested explicit docstring.

### Relocated/refactored

- `HomotopicalAlgebra.isLeftQuillen_iff_isRightQuillen` -> `CategoryTheory.Adjunction.isLeftQuillen_iff_isRightQuillen` (same mathematical statement and `adj` binder).
- `HomotopicalAlgebra.isLeftQuillen_iff_cofibrations_le_and_fibrations_le` -> `CategoryTheory.Adjunction.isLeftQuillen_iff_cofibrations_le_and_fibrations_le` (same statement and binder).
- Both existing Hovey specializations, `CategoryTheory.Adjunction.cofibrations_le_inverseImage_iff_trivialFibrations_le_inverseImage` and `CategoryTheory.Adjunction.trivialCofibrations_le_inverseImage_iff_fibrations_le_inverseImage`, now have one-line specialization proofs through `le_inverseImage_iff_of_wfs`; their statements are unchanged.
- Internal users `CategoryTheory.Adjunction.isRightQuillen`, `isQuillen_iff_isRightQuillen`, and `isQuillen_iff_cofibrations_le_and_fibrations_le` use Adjunction dot notation.
- The anonymous identity `example` is deleted.

No external TauCeti import of `Quillen.lean` or exact external call site of the changed declarations was present at the base commit. No imports changed. `u''`/`v''` are declared explicitly for the already-used composite categories.

## Instance-safety and proof APIs

`CategoryTheory.Adjunction.isLeftQuillen` and `CategoryTheory.Adjunction.isRightQuillen` remain ordinary projection lemmas, not global instances: their other adjoint/adjunction would be underdetermined. The safe composite/opposite instances install these facts only locally (`let _ := ...`) before `instIsQuillen` triggers the appropriate structural functor instance. Downstream `#synth`/examples confirm these chains actually fire without projection instances.

Opposite proofs use pinned `cofibrations_op`, `fibrations_op`, `trivialCofibrations_op`, `trivialFibrations_op`, `MorphismProperty.inverseImage_iff`, and `Functor.op_map`. There is no `change`, new import, or definitional-only opposite proof.

## Exact checks

Let `ROOT=/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/repo` and `M1=$ROOT/.ultramath/smxvqw3u7/m1`. The actual dependency checkout reported `git -C $ROOT/.lake/packages/mathlib rev-parse HEAD` = `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. Every Lean invocation below was preceded by `df -h`; all recorded 96 GiB available (>=10 GiB). Exact df/exit records are in `checks/df-and-exit-codes.log`.

1. Baseline: `python3 $ROOT/.skill/tauceti-contribute/scripts/tauceti.py --repo $ROOT lake env lean $M1/.scratch/Quillen.base.lean` -> exit **0**.
2. Candidate v1 with the same command on `.scratch/Quillen.m1.lean` -> exit **1**. Exactly two invalid functor-dot calls were reported at lines 81 and 113. They were replaced by fully qualified `IsLeftQuillen.map_trivialCofibration` / `IsRightQuillen.map_trivialFibration`; the failure is preserved verbatim in `checks/candidate-v1.out`.
3. Candidate v2 after those fixes and local-instance style cleanup -> exit **0**, no diagnostics (`checks/candidate-v2.out`).
4. Downstream `.scratch/Quillen.m1.tests.lean` -> exit **0** (`checks/downstream-v2.out`). `#check` confirms exact binders and that the shared WFS lemma has no model-category premises. `#synth` checks both identities and the identity adjunction; examples check both composites, both functor opposites, adjunction composite/opposite, mapped cofibration/fibration, and both weak-equivalence instances.
5. Compatibility `.scratch/Quillen.integrated.preview.lean` -> exit **0**, no diagnostics (`checks/integrated-preview.out`).
6. Static scans found no `sorry`, `admit`, custom `axiom`, `native_decide`, `set_option`, `nolint`, or `change` in the three delivered Lean sources. The proposed non-slice source and integration preview contain no `example`; the ten examples occur only in the test file. No metaprogramming or dependency changes were used.

These are focused direct elaborations through the required pinned wrapper against the identical-pinned existing Mathlib artifacts. No full or focused `lake build` was run, no `.olean.server` or Lake cache was linked/copied/deleted, and no verifier or public action was run.

## Coordinator remainder

- Merge this m1 head with m2's final Over/Under tail; the frozen 513-line preview demonstrates compatibility only for the stated m2 snapshot.
- Consolidate the global module documentation (identity/composite/opposite/slices separately from `Under.map x` pushout-precomposition, which is not composition) and final slice docstrings.
- Build the actual integrated file in the clean aligned r1 worktree with its own aligned artifacts, resolve any integration-only diagnostics, run lint/import checks, commit TauCeti-only changes, and run the full verifier on that committed tree.
- Produce the coordinator Q1-Q5 report/receipt. No successful integrated worktree build or full verification is claimed by this member report.
