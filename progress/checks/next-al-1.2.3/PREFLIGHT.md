# AccessibleLimits §1.2.3 preflight — presentable equifier factorization

Canonical `ModelCategoryTheory/AccessibleLimits/README.md:133–141`, at roadmap commit
`d6212b789d0151cde47b878ba843ca5c26e63bb1`, requires: under the standing `(κ, λ)` hypotheses,
if `F` preserves κ-presentable objects, every map `f : A ⟶ X` in `K` with `A` κ-presentable and
`X` in `equifier φ ψ` factors through a `Y` in the same equifier with `Y` κ-presentable in `K`.
The conclusion must include both maps and the factorization equation; it is not an accessibility
statement for the equifier and must not silently require `G` to preserve presentable objects.

The proof route is Positselski's Proposition 3.2: write `X` as a κ-filtered colimit of κ-presentable
objects, equalize `φ` and `ψ` successively along a `λ`-indexed chain of presentable objects, and use
that the κ-small chain colimit is κ-presentable. Preservation of that chain by `F` gives the final
equifier equation by cocone hom-ext. Required APIs are the local §1.2.1 equifier definition and
membership lemmas, Mathlib `isCardinalPresentable_of_isColimit`, and `Presentable/Dense.lean`.
The existing `TauCeti/CategoryTheory/Presentable/Equifier.lean` explicitly defers presentability;
current upstream has no competing target declaration.

Current upstream is `17de2ea512bca23894c5ace2c811dd69db791501`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Both proof branches start from the programme
integration `661545c04d8c764ecd85004da8a0da5f110e7a30`, which contains upstream main and the
accepted local equifier API. This use of an unmerged accepted dependency follows RULES.md §7;
the result stays on integration and is not an independently submittable PR until that dependency
has landed.

Fresh GitHub searches, saved under `api/`, returned zero open PRs for `equifier`, for
`equifier presentable`, and for `AccessibleLimits equifier`. The only open equifier or
AccessibleLimits Intention is this programme's own #7256; it is ownership confirmation, not a
collision. No external issue, comment, claim, push, or PR was made by this preflight.

Allocated with canonical shared rc2 packages and no full-cache setup:

- Direction A: `pr/equifier-presentable`, `../verify-equifier-presentable`: explicit transfinite
  `λ.ord.ToType` chain and cocone construction;
- Direction B: `al/equifier-presentable`, `../verify-equifier-presentable-alt`: independent
  library/API reduction or dense/costructured-arrow construction, avoiding a copy of A's recursive
  implementation.

Both directions must preserve the exact asymmetric hypotheses, expose named factorization data,
and derive the existential factorization theorem. Each must include a meaningful consumer and
compile its changed module before submission. No full verifier is authorized inside the run.
Disk after allocation is 70 GiB free; the 15/10 GiB small-build start/floor rules apply.

Launched `smxz0wx69` with two `moonshotai/kimi-k3.1-pro` members at maximum reasoning effort,
400 model steps per member and a 720-minute deadline. No candidate, coordinator replay, accepted
solution, full receipt, or external result exists at launch.
