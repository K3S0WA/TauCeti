# Trace-class duality and preduals of von Neumann algebras: state

Roadmap: VonNeumannAlgebras, V4.Core and the first items of V4.PositivePredual. Base: main at 454fb9bf9e.

## Proved

In this order; each branch contains the ones it waits for.

1. `claude/trace-class-duality` (470efa6e29), based on main. `TauCeti.traceClassDualEquiv 𝕜 E F : (F →L[𝕜] E) ≃ₗᵢ[𝕜] StrongDual 𝕜 S₁(E, F)`, `X ↦ (T ↦ Tr (X T))`; nuclear series in the trace norm; density of rank-one operators; separability; `WStarAlgebra (H →L[ℂ] H)`.
2. `claude/predual-weak-star-closed` (a526ea6f26), based on main. If `e : W →ₗᵢ StrongDual X` has weak-* closed range, then `range e.flip` is a predual of `W` and is isometric to `X ⧸ ker e.flip`.
3. `claude/ultraweak-weak-star` (50dd9fe609), based on 1. `TauCeti.traceClassUltraweakEquiv`; `exists_trace_comp_eq_inner_ampliation`.
4. `claude/von-neumann-predual` (d71021532a), based on 2 and 3. `Submodule.ultraweakDual`, `VonNeumannAlgebra.predual`, `WStarAlgebra M.toStarSubalgebra`, `wStarAlgebra_iff_exists_isPredual`, separability, lifts to trace-class operators of almost the same norm.
5. `claude/predual-jordan` (4050a9c96a), based on 4. Norm formula for selfadjoint functionals, and four positive functionals.
6. `claude/predual-separable` (9b6bfb4c68), based on 4. `VonNeumannAlgebra.separableSpace_predual_iff`: the predual of `M` is separable exactly when `M` acts faithfully on a separable closed invariant subspace.

After 1, 2 and 3 are on main, 4 is a single commit to cherry-pick; likewise 5 and 6, which do not depend on each other. The axiom check passes on all six; the lint of the repository was run on 1, 5 and 6, which contain the files of 2, 3 and 4 unchanged.

## A point of technique

Instances on a subspace `V` of `F →L[𝕜] E` can be found through the subspace topology or through the norm, and the two do not unify. So results on `V` are proved for a subspace of an abstract normed space and then applied, the dual is written `V.SubspaceDual`, and `IsPredual (𝕜 := 𝕜) (V := V)` gets its arguments by name.

## Open, in V4.Core

- **Faithful normal representation on a separable space.** `separableSpace_predual_iff` gives a separable closed invariant subspace `K` on which `M` acts faithfully. Missing: the restrictions `x|_K` form a von Neumann algebra on `K`. Idea: `x ↦ x|_K` is an injective star homomorphism, hence isometric, and it is ultraweakly continuous, as `Tr (x|_K T) = Tr (x (ι T ι⋆))` for the inclusion `ι` of `K`. The unit ball of `M` is ultraweakly compact (Banach–Alaoglu and `isInducing_evalOn_ultraweakDual`), so its image, the unit ball of the range, is ultraweakly closed. By the Krein–Šmulian criterion `Submodule.isClosed_iff_isClosed_inter_closedBall_zero_one`, transported by `traceClassUltraweakEquiv`, the range is ultraweakly closed; then use `StarSubalgebra.double_commutant_iff_isClosed_image_ultraweakOfCLM`.
- **Uniqueness of the predual** and **Sakai's theorem** (an abstract W⋆-algebra is isomorphic to a von Neumann algebra). Both need that multiplication in an abstract W⋆-algebra is separately weak-* continuous; this is not on main.
- **Checks of the roadmap** for groups: for a group with at least two elements, a nonzero trace-class operator `T` with `Tr (x T) = 0` for all `x` in the group von Neumann algebra. Take `T = ⟪δ_g, ·⟫ δ_g - ⟪δ_h, ·⟫ δ_h` with `g ≠ h`: the diagonal coefficients of an element of the group von Neumann algebra are all equal.

## Open, in V4.PositivePredual

- The same decompositions for abstract W⋆-algebras: transport along Sakai's theorem.
- For a positive functional: ultraweakly continuous, normal and completely additive are equivalent. Main has that ultraweakly continuous functionals are normal (`isNormalFunctional_of_continuousOn`) and that normal ones are completely additive. For the converse, local domination by a vector functional is open as #75137. After it: on a corner `e` with `φ (x⋆ x) ≤ ‖x ξ‖²` for `x` in `M e`, the functional `x ↦ φ (x e)` is `x ↦ ⟪η, x ξ⟫` by Riesz, hence in `M.predual`; and `‖φ - φ (· e_F)‖ ≤ φ(1)^(1/2) φ(1 - e_F)^(1/2) → 0` for finite sums `e_F` of a maximal family of such corners. `M.predual` is norm closed (`isPredual_predual.isClosed`), so `φ` lies in it.
