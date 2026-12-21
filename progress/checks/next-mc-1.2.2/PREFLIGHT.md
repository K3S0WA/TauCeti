# ModelCategories §1.2.2 preflight — 2026-12-21T19:23:05Z

Canonical `ModelCategoryTheory/ModelCategories/README.md:142–147` requires, for every model
category `C`, a right derivability structure on the inclusion of bifibrant objects into cofibrant
objects and a left derivability structure on the inclusion into fibrant objects. The intended APIs
are `BifibrantObject.ιCofibrantObjectLocalizerMorphism`,
`BifibrantObject.ιFibrantObjectLocalizerMorphism`, `IsRightDerivabilityStructure.mk'`, and
`IsLeftDerivabilityStructure.mk'`.

Upstream is `08f33bc6416fc0dd0d21d5d737bf199d45341239`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Current TauCeti has no target instance. Pinned
`BifibrantObjectHomotopy.lean` supplies both localizer morphisms and localized-equivalence
instances; focused searches found no existing right/left derivability instances for them.
`Localization/DerivabilityStructure/Constructor.lean` supplies the constructors and their
connectedness/nonempty-resolution obligations.

Open PR #64598 is K-flat/derived-tensor work and does not supply these bifibrant inclusion results.
No open `bifibrant` PR was found. Own #7256 includes §1.2.2 and is ownership confirmation, not a
collision. No new Intention, PR, issue or comment is created.

Ultramath run `smxxnh6l6` has two `moonshotai/kimi-k3.1-pro` members, 400 steps and 720 minutes.
Direction A applies both constructors and discharges resolution obligations directly; Direction B
uses exact opposite-category transport/duality. Both must deliver both public instances and a
consumer with the exact localizer morphism types.

- A: `pr/bifibrant-derivability`, `../verify-bifibrant-derivability`.
- B: `al/bifibrant-derivability`, `../verify-bifibrant-derivability-alt`.

Both are at the exact upstream base and use the matching packages. Small direct elaborations may
use the pinned Mathlib packages directly; no additional full cache or whole-library build/test is
allowed in this run. Disk at allocation is 46 GiB free, with the 15/10 GiB start/floor and bounded
cleanup rules active.
