# ModelCategories §1.3.1 Direction B — coordinator acceptance

Accepted `aca3ccfbfe19b4adc6c2cdc39f91a3f824626592` on `al/model-category-two-variable`, based on
`fba1d1f3e8742a9d5fe4b0307d90b341a9df23c2`. The exact three-file, 467-line change is:

- `TauCeti/CategoryTheory/Localization/SeparateBifunctor.lean`, 129 lines, SHA-256
  `114ce292d1f4af3707506c02193db2066a132becf60d0f30d5e17e996e4be186`;
- `TauCeti/AlgebraicTopology/ModelCategory/TwoVariable.lean`, 209 lines, SHA-256
  `a4099c56855d5b2f8b0c3ab4ffbd76bb1ea4b5d5de6c834f373c4ce33eb566c3`;
- `TauCeti/AlgebraicTopology/ModelCategory/TwoVariableConsumer.lean`, 129 lines, SHA-256
  `a88cafbdec87c9110c4bd1a6af4d1702ac0acaa73a4cdfeb1baa797e073f4c6c`.

## Statement and mathematical review

The independent construction lifts the second variable by `Localization.lift`/`liftNatTrans`, then
uses essential surjectivity and the flipped separate inversion hypothesis to obtain inversion in the
first variable. `separateLift₂` and `separateLifting₂` supply the canonical lifting isomorphism, and
transport along it proves product inversion. This is not Direction A's product-arrow factorization.

The model-specific proof restricts the postcomposed bifunctor to the two cofibrant full
subcategories, obtains both fixed-variable Brown/Derives witnesses, and identifies the restricted
form with `(Φ₁.prod Φ₂).functor ⋙ uncurry.obj F ⋙ L_E`. Further natural-iso transport gives the
postcomposed Derives result and existence. The arbitrary-`(LF, α)` theorem is exactly the
cofibrant-pair `IsIso ((α.app X₁).app X₂)` iff. The named derived pair uses Mathlib's actual
`leftDerived₂`/`leftDerivedCounit₂`; no parallel derived-pair construction is substituted.

The generic `SeparateBifunctor` module is the canonical home for this reusable localization result.
Its first scoped-lint run found two redundant identity-containment arguments, which the submitted
revision removes without changing the theorem. The concrete consumer installs the cochain model
structure, proves all objects cofibrant, uses actual canonical derived data and applies the exact
pair criterion. The dual Hom and two-set-structure Checks are explicitly deferred.

## Independent checks

All checks used the exact candidate at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 49 GiB free before replay.

- Actual TauCetiTools `long_lines.py`, the **4,342-job** `--wfail` three-module build and all three
  warning-fatal source replays passed.
- Added downstream checks proved the postcomposed Derives form and the reverse cofibrant-pair
  implication against Direction B's named canonical pair.
- All 23 principal axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.
  Native LocalAxioms checked **49 declarations across three modules, zero violations**.
- Exact-base scoped lint passed source/header guards and **46 declarations with 13 environment
  linters**. The explicitly scoped three-module system check passed.
- Three-file TauCeti-only scope, clean worktree, `git diff --check` and forbidden-construct scan all
  passed. The member's span audit has maximum 32 lines and widths are at most 100 columns.
- The coordinator replay ran foreground for about three minutes despite a background promise;
  MISTAKES.md entry 229 records that workflow error.

This is local acceptance as a second independent solution, not integration, full verification or
external CI. Direction A is selected for integration because its 312-line/two-module proof is
smaller than B's 467-line/three-module proof while supplying the same required conclusions. The
alternatives are not stacked. No full verifier, push, PR, issue, comment or publication is claimed.
Accepted at 2026-12-23T04:42:24Z.
