# AL §1.2.2 — ordinary mathematical argument

Roadmap: `ModelCategoryTheory/AccessibleLimits/README.md`, §1.2.2. The only target is: an equifier is replete, closed under every colimit preserved by its source functor `F`, and closed under every limit preserved by its target functor `G`.

Write `P = equifier φ ψ`, so `P X` means `φ_X = ψ_X`, where `φ, ψ : F ⟶ G`.

## Repleteness

Let `e : X ≅ Y` and assume `φ_X = ψ_X`. Since `F.map e.hom` is an isomorphism, it is epic. Naturality gives

`F.map e.hom ≫ φ_Y = φ_X ≫ G.map e.hom`

and the same equation for `ψ`. The right sides agree by the assumption. Cancelling the epimorphism `F.map e.hom` proves `φ_Y = ψ_Y`. Neither `G` nor any preservation axiom beyond a functor's automatic preservation of isomorphisms is needed.

## Colimit closure

Let `D : J ⥤ K`, let `c : Cocone D` be a colimit cocone, and assume `P (D.obj j)` for every `j` and `PreservesColimit D F`. Then `F.mapCocone c` is a colimit cocone. To prove `φ_c.pt = ψ_c.pt`, it suffices to check equality after precomposition with every leg `F.map (c.ι.app j)`. Naturality rewrites these composites as

`φ_(D.obj j) ≫ G.map (c.ι.app j)` and `ψ_(D.obj j) ≫ G.map (c.ι.app j)`,

which agree by `P (D.obj j)`. No preservation or colimit-existence hypothesis on `G` is used; `G.map c.ι` merely supplies the common postcomposites.

## Limit closure

Dually, let `c : Cone D` be a limit cone, assume `P (D.obj j)` for every `j` and `PreservesLimit D G`. The cone `G.mapCone c` is limiting. Equality of `φ_c.pt` and `ψ_c.pt` follows by postcomposing with every `G.map (c.π.app j)`. Naturality gives the common precomposites with `F.map (c.π.app j)`, and the diagramwise hypotheses identify the middle components. No preservation or limit-existence hypothesis on `F` is used.

## Public formulation and scope

The basic interfaces are the canonical repleteness class and explicit universal-cocone/cone membership lemmas with `[PreservesColimit D F]` and `[PreservesLimit D G]`, respectively. These require only a supplied `IsColimit`/`IsLimit`, not `HasColimitsOfShape`, `HasLimitsOfShape`, cocompleteness, completeness, accessibility, a cardinal, or a smallness hypothesis. Shape-level `ObjectProperty.IsClosedUnderColimitsOfShape`/`IsClosedUnderLimitsOfShape` corollaries under `PreservesColimitsOfShape J F`/`PreservesLimitsOfShape J G` are alternative canonical packagings of exactly the same two results, not new §1.2.3–§1.2.5 conclusions.

The existing fixed-point example on `Endofunctor.Algebra (𝟭 (Type u))` will be reused for a non-vacuous repleteness witness. Identical transformations instantiate all closure statements but are only the universal-equifier witness, not evidence for the general argument.

Later accessibility, presentability, filtered-colimit, creation, and joint-equifier results are deferred.
