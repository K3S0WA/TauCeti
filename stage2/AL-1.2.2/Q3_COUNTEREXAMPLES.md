# Q3 premise evidence (ordinary mathematics)

These are explicit countermodels, not arguments that a premise is needed merely because the Lean proof uses it. The categorical calculations are elementary and are recorded here rather than added to the library. They have not been separately Lean-formalized; the five target proofs themselves are pinned-compiled.

Throughout, `1` is a singleton set, `2 = {false,true}`, and `∅` is empty.

## A nonempty binary-colimit countermodel without preservation by `F`

Let `K` be the three-object thin category with objects `a,b,c`, identities, and exactly two nonidentity morphisms `a → c` and `b → c`. Thus `a` and `b` are incomparable. The object `c`, with those two morphisms, is the coproduct of `a` and `b`: any cocone with tip `d` forces `a ≤ d` and `b ≤ d`, hence `d = c`, and the mediating morphism is unique.

Define functors `F,G : K ⥤ Type` on objects by

- `F a = F b = ∅`, `F c = 1`;
- `G a = G b = ∅`, `G c = 2`.

On nonidentity morphisms, `F` and `G` use the unique functions out of `∅`; on identities they use identity functions. Functoriality is automatic in this thin category.

Define natural transformations `φ,ψ : F ⟶ G` as follows. Their components at `a` and `b` are the unique functions `∅ → ∅`. At `c`, let `φ_c : 1 → 2` select `false` and `ψ_c : 1 → 2` select `true`. Naturality at `a → c` and `b → c` holds because both composites have domain `∅`; at identities it is immediate. Hence `a,b ∈ equifier φ ψ`, while `c ∉ equifier φ ψ` because `false ≠ true`.

The source diagram is nonempty and discrete binary. Its colimit lies in the equifier diagramwise but its cocone point does not. Moreover, `F` does not preserve this coproduct: `F a ⊔ F b = ∅`, whereas `F c = 1`. Equivalently, the legs into `F c` are not jointly surjective. Therefore deleting `[PreservesColimit D F]` (or `[PreservesColimitsOfShape J F]` in the shape-level assertion) makes the claimed general closure false.

## The dual nonempty binary-limit countermodel without preservation by `G`

Use `Kᵒᵖ` for the same `K`, so `c` is now the product of `a,b` via `c → a` and `c → b`. Define `F` to be constant at `1`. Define `G` by `G a = G b = 1`, `G c = 2`; every structural map has target `1`, except identities, so the functors are well-defined.

Let `φ_a,ψ_a` and `φ_b,ψ_b` be the unique functions `1 → 1`, and let `φ_c,ψ_c : 1 → 2` respectively select `false,true`. Naturality holds since, after either order of composition with a leg `c → a` or `c → b`, the result is the unique map `1 → 1`. Diagramwise equifier membership holds at `a,b`, but fails at `c`.

Here `G` does not preserve the binary product: `G a × G b = 1`, whereas `G c = 2`. Equivalently, the two different maps `1 → 2` give two cone morphisms with the same projections, contradicting uniqueness in a limiting cone. Thus deleting `[PreservesLimit D G]` (or `[PreservesLimitsOfShape J G]`) makes the general conclusion false. No assumption on `F` can repair this countermodel.

## Why the displayed colimit/limit data hypotheses cannot be dropped

### Diagramwise membership `hD`

For either the colimit or limit statement, take `K = Type`, `F` constant at `1`, and `G` constant at `2`. Let `φ,ψ` be the natural transformations whose every component is respectively the constant map selecting `false,true`. Use a one-object, identity-only index category, the diagram with value `1`, and the identity-legged cocone or cone. That cocone/cone is an absolute colimit/limit, so every functor preserves it. But its sole diagram object (equivalently its point) is not in the equifier. Hence the conclusion fails when `hD` is removed while `hc` and preservation remain valid.

### Universal property `hc`/`hIsColimit`/`hIsLimit`

In the binary-colimit model above, use instead the one-object identity-only diagram with value `a`, and the cocone with point `c` and leg `a → c`. The diagram object satisfies the equifier. A colimit cocone for this one-object diagram is precisely an identity-legged (up to isomorphism) cocone, so every functor preserves all its actual colimit cocones; in particular the preservation premise remains available. But the displayed cocone is not a colimit because `a → c` is not an isomorphism, and `c` is not in the equifier. Thus `IsColimit c` cannot be removed. The dual one-object cone with point `c`, value `a`, and leg `c → a` in `Kᵒᵖ` gives the same justification for `IsLimit c`.

## Repleteness membership premise

The source membership `hX` in `of_iso e hX` is essential. With the constant functors `F = 1`, `G = 2` on `Type` and the false/true natural transformations above, the identity isomorphism at `1` exists but `1` is not in the equifier. An isomorphism alone cannot manufacture the source equation.

## Inputs needed to state the results

The categories `K,L,J`, their category structures, parallel functors `F,G`, natural transformations `φ,ψ`, the diagram `D`, and its co/cone `c` are needed to form the displayed types and conclusions; they are not extraneous proof-only premises. No other preservation, accessibility, cardinal, smallness, or global existence premise is retained, so no further Q3 necessity claim is made.
