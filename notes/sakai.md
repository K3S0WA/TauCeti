# Abstract W⋆-algebras: uniqueness of the predual and Sakai's theorem — state

Roadmap: VonNeumannAlgebras, V4.Core and the first items of V4.PositivePredual. Base: main at 454fb9bf9e. An abstract W⋆-algebra is a unital C⋆-algebra `A` with `P : Submodule ℂ (StrongDual ℂ A)` and `hP : P.IsPredual`.

## Proved

All without `sorry`. Each branch has one commit of its own, the last one, on top of what it waits for.

1. `claude/predual-star` (16ee47eba3), on #76631 (order) and #74043 (Dixmier–Ng). The star is weak-⋆ continuous; the positive functionals in `P` detect positivity and separate points.
2. `claude/wstar-jordan` (fcf8468abb), on 1. Hermitian `φ` in `P` is `a - b` with `a`, `b` positive in `P` and `‖a‖ + ‖b‖` arbitrarily close to `‖φ‖`; four positive functionals. It makes `claude/predual-jordan` (the same for concrete algebras) unnecessary.
3. `claude/predual-mul` (906781a7a9), on 1 and #76632 (projections span). Multiplication is separately weak-⋆ continuous; GNS representations of positive functionals in `P` are normal.
4. `claude/predual-unique` (bf4c7cff2f), on 3. A positive functional is in `P` exactly when it is `UpperScottContinuous`; the predual is unique; star isomorphisms are weak-⋆ homeomorphisms; `WStarAlgebra.predual`.
5. `claude/sakai` (db7fedcf5c), on 3. A faithful normal unital representation exists; the image of each one is a von Neumann algebra and its matrix coefficients span a dense subspace of `P`; `WStarAlgebra.exists_vonNeumannAlgebra_starAlgEquiv`.
6. `claude/separable-representation` (695dc2bd8f), on 5. `P` is separable exactly when `A` has a faithful normal unital representation on a separable Hilbert space.

None of them uses the trace-class branches. 2, 4 and 5 do not depend on each other.

## Open, with ideas

- **`A` is a W⋆-algebra exactly when it is isomorphic to a von Neumann algebra.** One direction is 5. For the other, `VonNeumannAlgebra.isPredual_predual` of `claude/von-neumann-predual`, transported by `Submodule.IsPredual.comap`. After both, `WStarAlgebra.isPredual_iff` identifies `WStarAlgebra.predual M` with `M.predual`.
- **`P` is the span of the normal positive functionals.** From 2 and 4: `P = span ℂ {ω | UpperScottContinuous ω}`, in one step each way. Then `P` is described by the order of `A` alone.
- **Exact Jordan decomposition** `‖φ‖ = ‖a‖ + ‖b‖` in `P`. Idea: a Hermitian `φ` in `P` attains its norm on the self-adjoint unit ball, which is weak-⋆ compact, on a nonempty compact convex face; an extreme point of this face is an extreme point of the ball, so `2 p - 1` for a projection `p`. Then `x ↦ φ ((2 p - 1) x)` is positive, since its norm is at most its value at `1`. So it is Hermitian, which gives `φ (p x) = φ (x p)`, and `a = φ (p · p)`, `b = -φ ((1 - p) · (1 - p))` are positive with `φ = a - b`. They lie in `P` by 3. Alternatively show that the terms of the decomposition in the whole dual, on main, are normal.
- **Normal is equivalent to completely additive**, for positive functionals. From completely additive to `P`, run the argument of 4 with projections: choose a maximal orthogonal family of good projections. This needs the local comparison below a projection to pass from projections to positive elements of a corner, by spectral approximation.
- **Normal star homomorphisms**: with 4, a unital star homomorphism that preserves suprema pulls positive functionals of the predual back into the predual; with 2 it does so for all functionals, so it is weak-⋆ continuous. Its image is weak-⋆ closed by the compactness argument of 5, after dividing by the kernel.
- **Countably decomposable** algebras: a faithful normal positive functional exists; 6 has the case of separable predual.

## Points of technique

- For the Hahn–Banach theorem in `WeakDual ℂ E`, state the lemma for an abstract Banach space `E` with `StrongDual ℂ E ≃ₗᵢ[ℂ] A`, and give `(E := WeakDual ℂ E)` and the convexity as `by exact hC`. For norm closed subspaces apply it in the whole dual and restrict the functional to `P`.
- `Submodule.mem_iff_forall_tendsto_zero` with `IsPredual.tendsto_nhds_of_unique_mapClusterPt` replaces the Krein–Šmulian theorem in all proofs of membership in `P`: show that a cluster point of a bounded net that tends to zero is zero.
- Uniqueness needs no decomposition of functionals: two preduals share their positive functionals, these separate points, and the unit ball is compact.
- Related work elsewhere: the blueprint of the Lean project LeanOA (https://j-loreaux.github.io/LeanOA/blueprint/) treats separate continuity and uniqueness of the predual after Sakai. The state of its Lean code was not checked.
