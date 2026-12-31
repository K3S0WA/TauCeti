# Relative unoriented bordism: plan (30 December 2026)

Roadmap: TangentialBordism §2.5 (B1.3) and §3.3 (B2.3). Claim TauCetiRoadmap#8535.
Base: claude/rel-bordism-base = claude/bordism-group merged with origin/main 9a5cc9ccf8.

## Definitions (they use `BordismCycle` and `Bordism` of main unchanged)

    BorderedModelSpace : ℕ → Type            0 ↦ ℝ⁰, n + 1 ↦ EuclideanHalfSpace (n + 1)
    borderedModel n : ModelWithCorners …     0 ↦ 𝓡 0, n + 1 ↦ 𝓡∂ (n + 1)
    structure RelBordismCycle (n) (X) (A : Set X)
      M compact Hausdorff smooth on borderedModel n;  f : C(M, X);  MapsTo f ∂M A
    structure RelBordism (s t : RelBordismCycle n X A)
      W compact Hausdorff smooth on 𝓡∂ (n + 1);  F : C(W, X)
      incl : s.M ⊕ t.M → ∂W smooth embedding;  F ∘ incl = (s.f, t.f)
      F z ∈ A for z ∈ ∂W outside the image of incl
    RelBordism.freeFace = ∂W minus incl (interior of s.M ⊕ t.M)
    RelBordismCycle.ofBordismCycle A, RelBordismCycle.boundary : BordismCycle n A

`𝓡∂ n` needs n ≠ 0, so dimension zero is a separate case of the model. A closed manifold is no
relative cycle on the nose for n > 0 (charts in ℝⁿ, not in the half-space); `HalfSpaceModel` of main
changes the charts, by a diffeomorphism which is the identity on points.

## Comparison with the roadmap and with Conner–Floyd

- Conner–Floyd, Ch. I §4, pp. 10–11 (oriented), §8, p. 18 (unoriented): (Mⁿ, f) with f : (M, ∂M) → (X, A)
  bounds if there are a compact B^{n+1} and F : B → X such that M is a regular submanifold of codimension
  zero of ∂B, F restricted to M is f, and F(∂B \ int M) ⊂ A. Two cycles are bordant if their disjoint
  union bounds. This is `RelBordism s t`: "regular" is "smooth embedding of codimension zero", and
  F(∂W \ int) ⊂ A is equivalent to F(∂W \ image) ⊂ A since f(∂M) ⊂ A (`mapsTo_freeFace`).
- §2.5 "a free boundary face maps into A": `mapsTo_freeFace`.
- §2.5 "Keep face intersections and map restrictions in the witness": the free face meets the ends exactly
  in their boundaries (`freeFace_inter_range_incl`), F restricts to the maps of the cycles by fields.
  No angle: ∂W is smooth, the corner of a manifold with faces is rounded. The free face is not extra data;
  that it is a manifold with boundary ∂M ⊔ ∂M' up to a collar is proved for the boundary map (6 below).
- Check "A empty: no free face": then F(freeFace) ⊂ ∅, so freeFace = ∅, ends are closed, incl is onto.
- Check "X = A: every class zero": `RelBordism.absorbRight`: an end over A is moved to the free face.
- Check ([0,1], {0,1}): `boundary` of the interval is its two end points; unoriented, so no sign.
- n = 0: cycles are finite sets over X without condition; W is a 1-manifold; ends embed as points.
- Not covered: structures, collar homotopies as data, triples (only through the groups), universes.

## Branches (as done; see relbordism.md)

On main: rel-bordism-basic, collar-extend, codim-zero-embedding, glue-regular-value, sublevel-embedding.
Then rel-bordism-sublevel, -cylinder, -end, -trans, -group (with bordism-group), -boundary, -exact;
on -exact: -triple; on -trans and sublevel-embedding: -cut; on both: -excision, then -mayer-vietoris.
The planned collar-push branch was not needed: the free face is replaced by a larger regular sublevel in ∂W.

## Used from main instead of our files

`BoundaryPushout`, `retainBoundary`, `retainBoundaryDiffeomorph`, `SmoothCollar.retain` replace GluingSteps and
RelBPiece; `IsBicollar.sideChartedSpace` is to replace `exists_chartedSpace_side` as far as possible;
`Diffeomorph.sumSumSumComm`, `isSmoothEmbedding_comp_diffeomorph` replace own lemmas.
Search: formal-math-library/quantum-topology has bordism categories and closed manifolds with maps, no relative
bordism group (words: relative bordism, bordant, cobord, relative cycle).
