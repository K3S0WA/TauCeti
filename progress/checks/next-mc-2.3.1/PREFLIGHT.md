# ModelCategories §2.3.1 preflight — 2026-12-21T19:56:59Z

Canonical `ModelCategoryTheory/ModelCategories/README.md:226–230` requires ordinary-map
homotopy extension: for a cofibration `i : A ⟶ B` between cofibrant objects, fibrant `X`, an
ordinary `f : A ⟶ X`, and a homotopy-category map `B ⟶ X` restricting to the class of `f`, produce
an ordinary `g : B ⟶ X` in that class with exact `i ≫ g = f`; prove the dual fibration statement
as well. Returning only a homotopy or a homotopy-class representative is insufficient.

Upstream is `02914fb202af6e52004f565026b67287c163bdb3`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Current TauCeti has no target theorem. Pinned
`FundamentalLemma.lean`, `LeftHomotopy.lean`, `PathObject.lean`, `Cylinder.lean` and the localization
quotient APIs supply the homotopy-class bijections and left/right homotopy relations.

Open PR #59134 is simplicial-action/homotopy-orbit work and does not supply the generic extension
theorem. Searches for `leftHomotopyClassToHom` found no open PR. Only own #7256 appears among
ModelCategories Intentions and does not claim §2.3.1. No new Intention, PR, issue or comment is
created.

Ultramath run `smxxp432g` has two `moonshotai/kimi-k3.1-pro` members, 400 steps and 720 minutes.
Direction A uses direct cylinder/path-object lifting; Direction B emphasizes localization/quotient
and opposite-category transport. Both must deliver both ordinary-map statements with exact
equations and class membership.

- A: `pr/homotopy-extension`, `../verify-homotopy-extension`.
- B: `al/homotopy-extension`, `../verify-homotopy-extension-alt`.

Both are at the exact upstream base and use the matching packages. Small direct elaborations may
use the pinned Mathlib packages directly; no additional full cache or whole-library build/test is
allowed in this run. Disk at allocation is 43 GiB free, with the 15/10 GiB start/floor and bounded
cleanup rules active.
