Canonical source: TauCetiRoadmap origin/main 6a08b506946b64b1a6cbdf32bbddf62fb0b1e0f4, AccessibleLimits README lines 222–241.

## Layer 3: Pseudopullbacks and isofibrations

### 3.1 Pseudopullbacks

**3.1.1.** Prove: under `(κ, λ)`, if `F : A ⥤ B` and `G : C ⥤ B` both preserve κ-presentable objects, then
`CategoricalPullback F G` is κ-accessible, a triple `(a, c, θ)` is κ-presentable exactly when `a` and `c`
are, and both projections preserve κ-filtered colimits, colimits of λ-indexed chains and κ-presentable
objects. (Pos, Cor. 5.1, p. 17.)

*Proof route.* The inserter of `(a, c) ↦ (F a, G c)` and `(a, c) ↦ (G c, F a)` gives quadruples
`(a, c, θ', θ'')`; the joint equifier of the two composites with identities gives the triples with `θ'`
invertible.

*Needs:* §1.1.3, §1.2.5, §2.1.4; Mathlib `CategoricalPullback`.

**3.1.2.** Prove the same for the iso-inserter of `P, Q : H ⥤ G`, the category of pairs
`(h, P h ≅ Q h)`. (Pos, Rem. 5.2, pp. 18–19.)

*Needs:* §3.1.1.
