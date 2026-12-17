# Tau Ceti programme log

Started: 2026-12-17T10:02:10+00:00

## New definitions

No new definition has been accepted yet. Before acceptance, each entry here will record the exact
roadmap text, exact Lean text, design rationale, and the Mathlib alternatives searched.

## Environment and provenance

- Base: upstream `main` at `065d36b321dbe968ff5cf845f6f55a8cce0ac8b9`.
- Merged prior target MC §4.1.4 from `model-category-recognition` at
  `a4d52a4c158ae056db97e26da92439594d2847b6`.
- Pins are inherited unchanged from upstream (`lean-toolchain`, `lake-manifest.json`).
- Stage 1 roadmap snapshot cloned from TauCetiRoadmap; its README files are authoritative.
- The connected-fork GitHub reader cannot read upstream-only PR #59133; its current public metadata
  and file patch were checked read-only through GitHub. No PR, issue, or comment was created.

## Target entries

### MC §4.1.4 — pre-existing Stage 1 dependency

- Lean name: `HomotopicalAlgebra.exists_modelCategory_of_generators`.
- File: `TauCeti/AlgebraicTopology/ModelCategory/Recognition.lean`.
- Statement: Hovey recognition of a cofibrantly generated model structure.
- Result: merged from `model-category-recognition`; not reproved or re-audited as new Stage 1 work.
- Follow-up: the second commit on the source branch weakened the two retract-argument lemmas to
  only the hypotheses used by their proofs.

### WFS §2.1.1 — overlap record

- Roadmap: every small morphism property in a locally presentable category admits the small object
  argument; suggested name `hasSmallObjectArgument_of_isLocallyPresentable`.
- Upstream overlap: open PR #59133 adds `hasSmallObjectArgument_of_isSmall` in
  `TauCeti/CategoryTheory/Presentable/SmallObjectArgument.lean`.
- Conservative choice: prove the roadmap statement independently in a separate module, mark it
  **not for submission**, and remove it in favour of upstream once that theorem reaches upstream
  `main`.
- Checks: pending.

