Canonical source: TauCetiRoadmap origin/main 6a08b506946b64b1a6cbdf32bbddf62fb0b1e0f4, AccessibleLimits README lines 272–294.

## Layer 4: Diagram categories

### 4.1 Functor categories

**4.1.1.** Prove: under `(κ, λ)`, for a κ-small category `C` and a κ-accessible `K` with colimits of
λ-indexed chains, `C ⥤ K` is κ-accessible and a functor is κ-presentable exactly when all its values
are. (Pos, Thm 6.1, p. 19.)

*Proof route.* The joint inserter of "source" and "target" from the product over objects to the product
over arrows gives families of maps; the joint equifier over composable pairs and over objects gives the
functors.

*Needs:* §1.1.3, §1.2.5, §2.1.5.

**Checks.**

- For `C` the category with two objects and one arrow, §4.1.1 recovers Mathlib's accessibility of
  `Arrow K`, which holds for every regular κ without the chain hypothesis.
- The bound on `C` is needed for the description of presentable objects: for `C` a discrete category with
  ℵ₁ objects, `K` sets, `κ = ℵ₁` and `λ = ℵ₀`, the constant functor at a point is not ℵ₁-presentable,
  being the ℵ₁-directed union of the functors that are a point on countably many objects and empty
  elsewhere, none of which receives a map from it.
