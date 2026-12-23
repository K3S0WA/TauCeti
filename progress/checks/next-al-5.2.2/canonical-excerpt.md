Canonical source: TauCetiRoadmap origin/main 6a08b506946b64b1a6cbdf32bbddf62fb0b1e0f4, AccessibleLimits README lines 318–340.

### 5.2 Accessibility

**5.2.1.** Prove: under `(κ, λ)` for an endofunctor `T` of `K`, the categories of coalgebras for `T`, for
a copointed structure on `T`, and for a comonad structure on `T` are κ-accessible with colimits of
λ-indexed chains, a coalgebra is κ-presentable exactly when its underlying object is, and the forgetful
functor preserves κ-filtered colimits and colimits of λ-indexed chains.

*Proof route.* The inserter of `(𝟭, T)` by §2.1.4, whose source functor is the identity, followed by the
joint equifier of §5.1.2 by §1.2.5, whose source functors are the forgetful functor and, for the
coassociativity, the forgetful functor again.

*Needs:* §1.2.5, §2.1.4, §5.1.2.

**5.2.2.** Prove: under `(κ, λ)`, if moreover `T` preserves κ-presentable objects, the same holds for the
categories of algebras for `T`, for a pointed structure on `T`, and for a monad structure on `T`. (AR,
Thm 2.78 is the cardinal-free form.)

*Proof route.* The inserter of `(T, 𝟭)`, followed by the joint equifier whose source functors are the
forgetful functor `U` for the unit law and `U ⋙ T ⋙ T` for the associativity; both preserve κ-presentable
objects by §2.1.4 and the hypothesis on `T`.

*Needs:* §1.2.5, §2.1.4, §5.1.2.
