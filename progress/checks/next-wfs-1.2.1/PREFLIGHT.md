# WeakFactorizationSystems §1.2.1 preflight — 2026-12-21T18:27:48Z

Canonical `ModelCategoryTheory/WeakFactorizationSystems/README.md:102–109` asks for the two-variable
closure theorem: if all `I₁`/`I₂` pushout-product corners lie in `K.rlp.llp`, then all
`I₁.rlp.llp`/`I₂.rlp.llp` corners lie there too. Hovey's proof transposes twice through pullback-hom
corners. The run requires actual `F.PushoutObjObj` structures and exact class membership, with two
independent closure steps and no model-category, monoidal or accessibility assumptions.

Upstream remains `08f33bc6416fc0dd0d21d5d737bf199d45341239`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Current TauCeti has no generic target theorem. Pinned
Mathlib supplies `rlp_llp_rlp`, `ParametrizedAdjunction.hasLiftingProperty_iff`, `PushoutObjObj`,
`PullbackObjObj` and `LiftingProperties/PushoutProduct.lean`.

Fresh API searches returned no open `adjunction of two variables` PR. File-level inspection found:
#59157 is projective simplicial-set cotensor work; #59140 is marked-anodyne work; #59146 is
spectra-focused. The latter adds an 87-line generic pullback-corner helper in
`TauCeti/CategoryTheory/LiftingProperties/ParametrizedAdjunction.lean`, but not the full
pushout-product closure theorem. It is an open-PR dependency and is neither copied nor used.
Only own #7256 appears among WeakFactorizationSystems Intentions and does not claim §1.2.1.

Ultramath run `smxxlx1ei` has two `moonshotai/kimi-k3.1-pro` members, 400 steps and 720 minutes.
Direction A uses direct Hovey square/lift transposition; Direction B builds a property-level corner
API. Both must finish with exact class membership for arbitrary closure maps.

- A: `pr/wfs-two-variable-calculus`, `../verify-wfs-two-variable`.
- B: `al/wfs-two-variable-calculus`, `../verify-wfs-two-variable-alt`.

Both are at the exact upstream base above and use the matching rc2 packages. Small direct
elaborations may use the fully verified §1.1.3 B build read-only. No additional full cache or
whole-library build/test is allowed in this run. Disk at allocation is 48 GiB free; the 15/10 GiB
start/floor and below-25 bounded-cleanup rules remain active.
