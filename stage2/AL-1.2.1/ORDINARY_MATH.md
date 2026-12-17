# AL §1.2.1: equifiers — ordinary mathematical plan

## Definitions

For categories `K,L`, parallel functors `F,G : K ⥤ L`, and natural
transformations `φ,ψ : F ⟶ G`, put

```
equifier φ ψ = { X : K | φ_X = ψ_X }.
```

For an arbitrary index type `ι`, families `F,G : ι → (K ⥤ L)`, and
`φ,ψ : ∀ i, F i ⟶ G i`, put

```
jointEquifier φ ψ = { X : K | ∀ i, (φ i)_X = (ψ i)_X }.
```

The families may vary both functors with `i`. No bound, nonemptiness, or
smallness condition on `ι` is needed to state this definition.

Both are object properties. Their categories are the existing
`ObjectProperty.FullSubcategory`: an object is an underlying object together
with its membership proof, and a morphism is just a morphism between the
underlying objects. In particular, morphisms need no extra equivariance
condition beyond the category structure of `K`; the inclusion is
`ObjectProperty.ι`.

## Elementary proofs

1. `mem_equifier_iff` and `mem_jointEquifier_iff` are true by expanding the
   defining formulas. The separate introduction and elimination lemmas are
   the two directions of these equivalences.
2. If `φ = ψ`, each component equation is reflexivity, so the single
   equifier is the top object property. Similarly, `jointEquifier φ φ` is
   top: for each `X` and `i`, reflexivity proves the component equation.
3. For a constant family indexed by `Unit`, universal quantification over
   `Unit` is equivalent to its value at `()`. Hence the joint equifier is
   the single equifier.
4. Taking `F = G = 𝟭 K` and `φ = ψ = 𝟙` in item 2 gives the required
   non-vacuity example. The same construction with a constant `Unit` family
   witnesses the joint definition.
5. Let `K = Endofunctor.Algebra (𝟭 (Type u))`, the category of sets with an
   endomorphism and equivariant maps. The structure maps form a natural
   transformation from the forgetful functor to itself by the defining
   compatibility of algebra morphisms. Comparing it with the identity,
   membership at an algebra `A` is `A.str = 𝟙 A.a`; pointwise this is
   `∀ x, A.str x = x`. Thus the chosen endomorphism is the identity (every
   point is fixed). This does not assert that the equifier is a product, an
   equalizer category, or the subtype of fixed points of one arbitrary map.

## Deliberate scope limits

No repleteness, colimit/limit closure, accessibility, or presentability
statement is included: these are AL §§1.2.2–1.2.5, not §1.2.1. No converse
claim about arbitrary 2-categorical equifiers is made.
