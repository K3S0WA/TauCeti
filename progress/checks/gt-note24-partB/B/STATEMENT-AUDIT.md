# Direction B statement audit

Source: `claude-notes` `71bb5753df36`, note 24 B.2, and the current
[GeometricTopology roadmap §3.2](https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/TauCetiRoadmap/GeometricTopology/README.md).
The roadmap sentences were checked against the elaborated signatures in `Consumer.lean`.

## GT3.2.03

`Diffeomorph.ofSmoothFamilyEquiv` has domain `Diffeomorph.SmoothFamily`, the subtype of raw
`P → M ≃ₘ^n⟮I,J⟯ N` families with `ContMDiff (I'.prod I) J n` adjoints, and codomain
`Diffeomorph.ContinuousSmoothFamily`, the subtype of `C(P, M ≃ₘ^n⟮I,J⟯ N)` with the same
smooth-adjoint property. Its inverse unbundles the continuous map; `.ofSmoothFamily_apply`
proves the right inverse law. Thus it is precisely the required bijection, generalized to two
manifolds rather than restricted to self-diffeomorphisms.

`Diffeomorph.continuous_adjoint` separately proves continuity of every adjoint by composing the
existing forgetful map with `ContinuousMap.continuous_uncurry_of_continuous`. No continuity
converse is inferred merely from `ContMDiff.continuous_diffeomorphWeakWhitney`.

## GT3.2.04

`TauCeti.absRotationFamily` is a `C(ℝ, Diff (𝓡 1) Circle ∞)`, with computation rule
`absRotationFamily t z = Circle.exp |t| * z`. The negative theorem is literally

```lean
¬ ∃ f hf, Diffeomorph.ofSmoothFamily f hf = absRotationFamily
```

so the map is continuous but not in the image. Evaluation at `z = 1`, the circle's complex
inclusion, and unequal right/left derivatives `i` and `-i` at zero prove the negative claim.

## GT3.2.05

`SmoothFamily.jointWeakWhitneyTopology` is induced from the joint manifold weak-Whitney
topology on adjoints; `compactOpenTopology` is induced through `ofSmoothFamily` from
`ContinuousMap.compactOpen`. The theorem `jointWeakWhitney_le_compactOpen` is the continuous
identity comparison in the correct direction: joint weak-Whitney convergence is finer.
It reuses `ContMDiffMap.continuous_manifoldWeakWhitneyCurry`, continuous evaluation, and
continuous uncurrying; it does not use the homotopic approximation theorem.

## GT3.2.06

`not_continuous_adjoint_compactOpen_circle` states non-continuity of adjoints from the
compact-open-induced topology to the joint weak-Whitney topology.
`jointWeakWhitney_lt_compactOpen_circle` separately states strictness of the induced topologies.
The oscillating family is indexed by `k+1`, a harmless reindexing of the prescribed
`exp (i sin (kθ) / k) z`. `oscillatingPhase_exp` proves the exact formula, and
`hasDerivAt_oscillatingRotationFamily_zero` proves derivative `Complex.I * z` at zero in the
ambient complex numbers, i.e. `i z`. `tendsto_ofSmoothFamily_oscillating` proves convergence to
`circleIdentitySmoothFamily` in `C(Circle, Diff(Circle))` with compact-open topology.

The proof uses composition and derivative continuity to contradict `i = 0`; it does not use
GT3.2.14, any §3.3 result, TauCetiRoadmap#285, a custom axiom, `native_decide`, `set_option`, or
a homotopic approximation result.
