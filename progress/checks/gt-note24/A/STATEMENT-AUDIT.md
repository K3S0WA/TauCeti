# Statement audit — Direction A

## Exact committed declaration

`Diffeomorph.exists_homotopy_ofSmoothFamily` at commit
`d2866371464333ec57567c4a914642a8e70a0077` states, for real finite-dimensional
boundaryless compact manifolds `P` and `M` with their Hausdorff and manifold instances:

```lean
∃ g : P → M ≃ₘ^∞⟮I, I⟯ M,
  ∃ hg : ContMDiff (I'.prod I) I ∞ fun z : P × M ↦ g z.1 z.2,
    f.Homotopic (ofSmoothFamily g hg)
```

The input `f` is an arbitrary `C(P, M ≃ₘ^∞⟮I, I⟯ M)`. The homotopy is a genuine
`ContinuousMap.Homotopy` in the weak Whitney diffeomorphism space, not a homotopy of
underlying maps. Every intermediate value is proved to belong to the range of
`Diffeomorph.toContMDiffMap`, so every slice is a diffeomorphism. The final map is definitionally
`Diffeomorph.ofSmoothFamily g hg`, with joint `C^∞` regularity on `P × M`. There is no
endpoint-fixed or path-only hypothesis. Empty `M` is handled separately.

## Target fidelity

This is a complete boundaryless helper, **not** a completion of unrestricted GT3.2.14.
The roadmap prose does not impose boundarylessness on `P` or `M`, so this commit does not claim
that target. No statement was weakened silently: the two boundaryless instances are visible in
`#check @Diffeomorph.exists_homotopy_ofSmoothFamily` (`logs/final-consumer.log`).

## Precise remaining obstacle

1. `Diffeomorph.isOpen_range_toContMDiffMap` requires `[I.Boundaryless]`. The compact-open-range
   route cannot be applied to a manifold with boundary. For example, on `M = [0,1]`, the maps
   `g_ε(x) = x - ε x^2` converge in `C¹` to the identity but are not surjective for `ε > 0`.
   Thus the present open-range argument does not even have an available statement there. This is
   an API obstacle, not a claim that smoothing with boundary is mathematically false.
2. `ContMDiffMap.dense_setOf_contMDiff` also requires `[I.Boundaryless]`. Its proof uses
   `isOpen_extChartAt_target`, which is false for genuine boundary/corner charts. The parameter
   manifold `P` therefore cannot be left unrestricted without a new strong-density result for
   manifolds with corners. The initial Banach approximation does not need this assumption; only
   the final strong smoothing step uses it.

No collar/gluing workaround, second embedding type, weakened theorem, `sorry`, new axiom,
`native_decide`, or `set_option` was introduced.
