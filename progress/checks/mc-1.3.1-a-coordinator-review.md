# ModelCategories §1.3.1 Direction A — coordinator acceptance

Accepted `80eceed808539c562bb0f1753934f32bcf338d82` on `pr/model-category-two-variable`, based on
`fba1d1f3e8742a9d5fe4b0307d90b341a9df23c2`. The exact two-file, 312-line change is:

- `TauCeti/AlgebraicTopology/ModelCategory/TwoVariable.lean`, 134 lines, SHA-256
  `8d1527b112fd57d39c42beb8698abee12ae1810106f01f81f1450268f36a5637`;
- `TauCeti/AlgebraicTopology/ModelCategory/TwoVariableConsumer.lean`, 178 lines, SHA-256
  `015ea9bbadc61c0eaecae97a2639b8f568d4e95757f9587ae83c658d295664d1`.

## Statement and mathematical review

The product `Derives` proof expands the uncurried map into the first-variable map at the original
second object followed by the second-variable map at the target first object. Brown applies in each
variable at cofibrant intermediate objects; localization inverts both factors and their composite.
The postcomposed-bifunctor form follows by the standard natural isomorphism, not a fixed-variable
substitute. Product left derivability and pointwise existence give `HasLeftDerivedFunctor₂`.

The final theorem is exactly the arbitrary-`(LF, α)` equivalence between
`LF.IsLeftDerivedFunctor₂ α (weakEquivalences C₁) (weakEquivalences C₂)` and
`∀ X₁ X₂, IsCofibrant X₁ → IsCofibrant X₂ → IsIso ((α.app X₁).app X₂)`. Arbitrary `F`, identity
containment, two-out-of-three and genuine localization remain; there is no Quillen, all-object or
all-map strengthening.

The cochain consumer installs one coherent model/category structure, proves every object cofibrant,
uses actual `leftDerived₂`/`leftDerivedCounit₂`, and applies product Derives, existence and the pair
criterion. Its arbitrary Brown-functor inversion and `selfLeftDerived_of_brown` cover the positive
self-derived Check. The negative/dual Hom check and the MC §1.2.1 two-set-structure Check are
explicitly deferred, not silently omitted.

## Independent checks

All checks used the exact candidate at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 49 GiB free before replay.

- Actual TauCetiTools `long_lines.py`, the **4,338-job** `--wfail` two-module build and both
  warning-fatal source replays passed.
- A new downstream module checked the postcomposed product `Derives` form and the **reverse**
  direction of the cofibrant-pair criterion against the actual canonical pair. Its first version
  omitted the consumer's local instances and noncomputable section; correcting only that scratch
  module passed. No candidate source changed.
- All 15 principal axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.
  Native LocalAxioms checked **35 declarations across two modules, zero violations**.
- Exact-base scoped lint passed source/header guards and **34 declarations with 13 environment
  linters**. The explicitly scoped two-module system check passed.
- Two-file TauCeti-only scope, clean worktree, `git diff --check` and forbidden-construct scan all
  passed. All new declarations are below 50 lines and widths are at most 100 columns.
- The remaining replay ran foreground for about seven minutes despite a background promise;
  MISTAKES.md entry 228 records this and the scratch-instance repair.

This is local acceptance, not integration, full verification or external CI. Direction B remains
active on its independent two-stage localization proof. No full verifier, push, PR, issue, comment
or publication is claimed. Accepted at 2026-12-23T04:26:23Z.
