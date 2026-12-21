# ModelCategories §3.1.1 preflight — 2026-12-21T20:31:03Z

Canonical `ModelCategoryTheory/ModelCategories/README.md:283–287` requires definitions of when a
cocone exhibits a homotopy colimit and when a cone exhibits a homotopy limit, using Hom bijections
from `L X ⟶ Y` to `L_J F ⟶ Ho(const) Y`, and proofs that these properties are independent of the
chosen localization(s) at `W`. An ordinary-colimit or abstract-Kan-extension assertion without the
exact predicates and invariance proof is insufficient.

Upstream is `c3f54c2e8b4c61f172fb7429e824067a355e3128`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Current TauCeti has no generic model-category
homotopy-colimit definition or localization-invariance theorem, and focused Mathlib searches found
no ready-made predicate satisfying the exact statement. Open PRs #64773, #64741 and #64711 are
quasicategory/simplicial-set constructions and do not supply this target. `homotopy colimit` PR
search returned zero. Own #7256 does not claim §3.1.1.

The corrected run is `smxxqbt57`: two `moonshotai/kimi-k3.1-pro` members, 400 steps and 720 minutes.
An earlier launch `smxxqaw9k` accidentally used the default 8 members/100 steps and was stopped
immediately before any useful work was registered; it is not an active or completed proof run.

Direction A uses direct universal-property and localization transport; Direction B uses a
derived/Kan-extension or orthogonality formulation while still delivering the exact predicates and
invariance statements.

- A: `pr/homotopy-colimit`, `../verify-homotopy-colimit`.
- B: `al/homotopy-colimit`, `../verify-homotopy-colimit-alt`.

Both are at the exact upstream base and use the matching packages. Small direct elaborations may
use pinned Mathlib directly; no additional full cache or whole-library build/test is allowed in
this run. Disk at allocation is 41 GiB free, with the 15/10 GiB start/floor and bounded cleanup
rules active.
