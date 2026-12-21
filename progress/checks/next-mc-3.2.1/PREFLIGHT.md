# ModelCategories §3.2.1 preflight — 2026-12-21T21:26:40Z

Canonical `ModelCategoryTheory/ModelCategories/README.md:342–348` requires projective model
structures on arrows, spans and commutative squares, with levelwise weak equivalences and
fibrations; the exact arrow-cofibration condition using the source component and the pushout corner
into the target of `g`; and the exact span-cofibrancy condition (three cofibrant objects and two
cofibration legs). `ModelCategory.mk'` and the Reedy API are available, but no ready-made generic
projective model structure satisfying the full statement was found.

Upstream is `c3f54c2e8b4c61f172fb7429e824067a355e3128`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Current TauCeti has no target structure. Open PRs
#59157, #59133, #59134 and #59127 concern simplicial actions/spectra, not this generic result.
`arrows spans` PR search returned zero. Own #7256 does not claim §3.2.1.

Ultramath run `smxxsba81` has two `moonshotai/kimi-k3.1-pro` members, 400 steps and 720 minutes.
Direction A builds the WFS and pushout-latching conditions directly; Direction B uses a
Reedy/direct-category or structured specialization while independently proving both iff results.

- A: `pr/projective-arrows-spans`, `../verify-projective-arrows`.
- B: `al/projective-arrows-spans`, `../verify-projective-arrows-alt`.

Both are at the exact upstream base and use the matching packages. Small direct elaborations may
use pinned Mathlib directly; no additional full cache or whole-library build/test is allowed in
this run. Disk at allocation is 38 GiB free, with the 15/10 GiB start/floor and bounded cleanup
rules active. No injective model structure or simplicial-set/spectrum-specific structure may be
substituted for the generic projective statement.
