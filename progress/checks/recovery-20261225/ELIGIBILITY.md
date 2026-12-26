# Submission eligibility audit — corrected 2026-12-26

This replaces the historical zero-eligibility conclusion of 2026-12-25. The earlier audit was based
on upstream `a95df791fb4503b05fe4d06415952ec2dc2634cf` and open TauCeti#66097; that conclusion is
not valid for the current upstream.

- Current upstream: `a31b7cbf0fdf6b09aec33aa02e503d4375e3b711`.
- TauCeti#66097 no longer blocks anything: TauCeti#20726 is merged and provides
  `TauCeti/CategoryTheory/SmallObject/LocallyPresentable.lean`, including the small object argument
  for every small morphism class in a locally presentable category.
- `pr/sub-filtered-generation` is eligible and has been created at `f17f4e93033edd4f1fb05e830f577d0acbcce119`.
  Its exact three-file gate passed: 2,774-job build, scoped lint 92 declarations/no findings and
  native LocalAxioms 93 declarations/zero violations.
- Claude is submitting `pr/sub-solution-set-condition` and `pr/sub-accessible-wfs` today. Those
  reserved branches are not recreated or modified by this coordinator.
- Other blockers remain target-specific: TauCeti#63040 still blocks the model-category chains that
  import `ModelCategory/Quillen.lean`; reserved own prerequisites and files must land before their
  dependents can be submitted without stacking. No blanket zero-eligibility claim is made.
- The eleven finished `pr/sub-*` refs remain unchanged, and off-limits rows remain off limits.
- `Presentable/OrdinalChains.lean` remains an ineligible wrapper module. Its imports have been
  removed from all five accessible-limits consumers in favour of the Mathlib lemmas directly.
  Integrated head `45bd855379635e85e6c66e78ed2323f981c9a550` passes build, scoped lint and
  native LocalAxioms 207/0. AL §1.2.4 and later become candidates when their reserved
  prerequisites are complete.

The exact per-section waiting lines in `SUBMISSIONS.md` are historical except where superseded by
this correction and the new submission entry.
