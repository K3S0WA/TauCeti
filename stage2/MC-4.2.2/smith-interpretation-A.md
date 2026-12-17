# Independent mathematical reading of the Smith API batch

Throughout, write `Cof(I) = I.rlp.llp` and `T = Cof(I) ⊓ W`. Thus `Cof(I)` consists of maps having the left lifting property against every map having the right lifting property against all of `I`, and `T` is the intersection, not a union or a lifting class. All inclusions below are pointwise inclusions of morphism properties.

## 1. One-summand colimit pushout

`X` and `Y` are two diagrams on the same discrete index type `α : Type w`, with the two stated colimits (equivalently here, coproducts) available. The natural transformation `τ` consists of component maps `τ_a : X_a → Y_a`. At the selected index `i`, the only assumption is `K τ_i`. At every other index `a ≠ i`, `τ_a` is an isomorphism, not necessarily an identity and not necessarily a map between definitionally equal objects.

The conclusion concerns the **whole induced colimit map**

```
colim X ⟶ colim Y,
```

not merely the selected component: `K (colimMap τ)`. Informally, away from `i` the two diagrams differ only by component isomorphisms, while at `i` they differ by `τ_i`; up to the relevant canonical isomorphisms this is a coproduct of `τ_i` with identities, and is obtained by cobase change from `τ_i`. Stability of `K` under pushouts along arbitrary maps, together with compatibility with isomorphisms, yields the stated membership.

This is not a hypothesis that every component belongs to `K`, and it is not yet a general arbitrary-coproduct closure theorem. Only the two displayed diagrams need colimits; no global `HasCoproducts` assumption occurs. Nor does the conclusion say that `colimMap τ` is definitionally equal to `τ_i` or to a chosen pushout map.

## 2. Coproduct saturation

The three structural ingredients listed by the declaration are:

1. `HasCoproducts.{w} C`: the category has all coproducts indexed by types in `Type w`;
2. `K.IsStableUnderCobaseChange`: every pushout of a `K`-map along an arbitrary map is again in `K`;
3. `IsStableUnderTransfiniteComposition.{w} K`: `K` is closed under transfinite compositions over the relevant well-ordered continuous chains indexed at universe `w`.

Strictly speaking, only (2) and (3) are closure assumptions **on `K`**; (1) is an existence assumption on `C`. Describing the theorem as having three independent saturation hypotheses on `K` would therefore be misleading. There is no separate retract-stability or coproduct-stability premise. Multiplicativity/identity closure and isomorphism compatibility used by the API are not additional explicit binders here.

The conclusion is full `w`-small coproduct closure: for every index `α : Type w` and every family `f_a : X_a → Y_a` with all `f_a ∈ K`, the induced coproduct map

```
∐_a X_a ⟶ ∐_a Y_a
```

belongs to `K`. This includes arbitrary `w`-small index types, not just finite coproducts or the one-nonisomorphic-summand situation of item 1. It says nothing automatic about indices in larger universes.

## 3. `IsDenseBetween` and its API

For fixed properties `J`, `I`, and `W`, the definition says: for every `i : A → B` in `I`, every `f : X → Y` in `W`, and every commutative square `sq : i → f` in the arrow category, there are an object `P`, an object `Q`, a map `j : P → Q` in `J`, and arrow-category morphisms

```
a : i ⟶ j,    b : j ⟶ f,    a ≫ b = sq.
```

Thus the original square factors through a square over a `J`-map. This is stronger in form than merely naming a map `j`: it includes the two commutative squares and the equality of their composite with the original square. It is not by itself a diagonal-lift assertion, a factorization of the single map `f`, or a statement that `i` factors as an ordinary composite with `j`.

The witnesses `P`, `Q`, `j`, `a`, and `b` occur inside the `∀ sq`, so all may depend on `i`, `f`, and `sq`. No uniform intermediate map for all squares, no canonical choice, and no functoriality is asserted. `J`, `I`, and `W` remain fixed throughout.

There is **no general requirement** `i ∈ J` or `I ≤ J`; only the existentially selected intermediate `j` must belong to `J`. In the discrete `Fin 2` example, the only maps are the identities on its two objects and `J` consists of those two maps (equivalently, all maps in that category). Each possible `i` is therefore in that example's `J`, and one can take the intermediate map to be `i`. That is a feature of the example, not an extra clause of `IsDenseBetween`.

`of` is just the introduction principle for exactly this universally/existentially quantified definition. `exists_factorization` is its elimination principle for one chosen `i`, `f`, and square, returning the intermediate map, its `J`-membership, the two squares, and their composite equality. Neither adds uniformity. The word “dense” here should not be confused with density of a functor, injectivity, accessibility, or a small-object argument.

## 4. Lifting consequences

### (a) Density gives one inclusion of right-lifting classes

If `IsDenseBetween J I W`, then

```
W ⊓ J.rlp ≤ I.rlp.
```

Explicitly, if `f` belongs to `W` **and** has the right lifting property against every map in `J`, then `f` has the right lifting property against every map in `I`. Given a square from `i ∈ I` to `f`, density factors it through some `j ∈ J`; a lift for the `j`–`f` square yields the required lift for the original square.

This is not the assertion `W ≤ I.rlp`, `J.rlp ≤ I.rlp`, or an equality. The intersection hypothesis on `f` is essential. No smallness or small-object-argument hypothesis appears in this lemma.

### (b) Small-object saturation inclusion

Assume the small object argument is available for `J` at universe `w`, `K` is closed under retracts, pushouts along arbitrary maps, `w`-small coproducts, and `w`-small transfinite composition, and `J ≤ K`. Then

```
J.rlp.llp ≤ K.
```

So every map with LLP against all `J`-injective maps belongs to `K`. It is the double-orthogonal saturation of `J`, not merely `J` itself, that is being bounded by `K`. The conclusion is only this inclusion, not an equality. `HasSmallObjectArgument.{w} J` is an actual packaged hypothesis and must not be silently replaced by, or confused with, just `J.IsSmall`.

### (c) Exact equality from a supplied dense class

Put `T = I.rlp.llp ⊓ W`. The third lemma assumes:

- all `w`-small coproducts exist in `C`;
- the `w`-small object argument is available for `J`;
- `W` has two-out-of-three and is closed under retracts;
- `T` is closed under cobase change and `w`-small transfinite composition;
- `J ≤ T` and `IsDenseBetween J I W`.

It concludes the equality in the displayed direction

```
J.rlp.llp = T = I.rlp.llp ⊓ W.
```

In particular, the forward inclusion `J.rlp.llp ≤ T` uses the preceding saturation lemma. The required retract stability of `T` comes from retract stability of `I.rlp.llp` and of `W`. The required `w`-coproduct stability of `T` is constructed internally by item 2 from `HasCoproducts`, cobase-change stability, and transfinite-composition stability. Consequently, unlike lemma (b), this lemma has **no separate coproduct-stability binder for `T`**. This is a derived instance, not a missing premise.

Density here is specifically of `J` between source class `I` and target class `W`. There is no `I.IsSmall` assumption and no `hI : I.rlp ≤ W` in this lemma. There is also only a small-object-argument assumption for `J`, not one for `I`. The lemma is a conditional saturation/lifting result for an already supplied `J`; it is not the full model-category existence theorem.

A useful consequence of the equality is `J.rlp = T.rlp`, by applying `rlp` and using the Galois-identity `(J.rlp.llp).rlp = J.rlp` (`rlp_llp_rlp` in the standard API). That right-lifting-class equality is derived, rather than being the displayed conclusion.

## 5. Existential construction of a small dense class

Assume `C` is locally `w`-presentable, `I` is a `w`-small morphism property, `W` has two-out-of-three, `I.rlp ≤ W`, and `SolutionSetConditionAt.{w} W I`. The last inclusion means every map with RLP against all of `I` is in `W`; it is not `I ≤ W` or the reverse inclusion.

The solution-set condition supplies, for each source map `i ∈ I`, a small `W₀,i ≤ W` through which every square from `i` to any `f ∈ W` factors. The particular intermediate solution-set map and factorization can depend on the square. It is not one solution-set map working for all sources or all squares.

The theorem then asserts the existence of **one morphism property `J`** satisfying all three conclusions:

1. `J.IsSmall.{w}`: smallness is asserted of the constructed `J` (as a class of arrows), not of `W` as a whole;
2. `J ≤ I.rlp.llp ⊓ W`: every `j ∈ J` is both in the LLP saturation of `I` and in `W`;
3. `IsDenseBetween J I W`: for every individual square from `I` to `W`, some `j ∈ J` and two arrow-category squares factor that square through `j`.

The construction selects enough maps arising from the solution-set squares, the relevant pushout, and an ordinary small-object factorization to serve as all these density witnesses. It would be overstrong to say that `J` is just `W₀,i`, that it contains `I`, or that it equals all of `I.rlp.llp ⊓ W`. The exported proposition does not provide an explicit enumeration of its elements beyond the construction and the three stated properties.

Density remains per square; the intermediate object/map may vary with the square. This theorem alone does not assert `J.rlp.llp = I.rlp.llp ⊓ W`, a model structure, an injectivity statement, or accessibility of `W`. Local presentability is an assumption on `C`, not an accessibility assumption on the class `W`.

Notably, `W.IsStableUnderRetracts` is **absent** from this helper. The closure assumptions on `T` used later are absent too. Those later hypotheses must not be read backwards into item 5, and item 5 must not be cited as though it already discharged them.

## 6. `smithModelCategory`: a named choice

For fixed `W`, `I`, and a supplied `J`, the named definition assumes local presentability of `C`, smallness of both `I` and `J`, two-out-of-three and retract stability of `W`, cobase-change and transfinite-composition stability of `T`, `hI : I.rlp ≤ W`, `hJ : J ≤ T`, and `hd : IsDenseBetween J I W`. These are inputs, not conclusions. In particular, item 6 does not itself construct `J` and is not a construction from local presentability alone.

The definition produces an actual term

```
smithModelCategory ... : ModelCategory C.
```

It is a noncomputable named witness chosen from a private existence theorem, rather than a proposition asserting merely that some model category exists. It supplies no uniqueness, canonicity, algorithm, or independence of the chosen witnesses. Privacy of the underlying existence helper is a public-API/source organization issue, not by itself a mathematical gap: the public definition and its characterization lemmas are the usable interface.

For that chosen model category, the lemmas give the exact class identifications

```
weakEquivalences     = W
cofibrations         = I.rlp.llp
fibrations           = (I.rlp.llp ⊓ W).rlp = T.rlp
trivialCofibrations  = I.rlp.llp ⊓ W       = T
trivialFibrations    = I.rlp.
```

Thus exact fibrations **and** exact trivial fibrations are present; it would be inaccurate to summarize the API as identifying only weak equivalences and cofibrations, or only the trivial classes. Using items 2–4, fibrations may equivalently be described as `J.rlp`, but the displayed fibration lemma is the exact `T.rlp` statement above.

`hJ` says each map of `J` is already in `T`; together with the later saturation equality, this makes `J` a small generating class for the trivial cofibrations, not necessarily the class of all trivial cofibrations itself. Likewise `I` generates `I.rlp.llp` by double orthogonality rather than being asserted equal to it.

`@[instance_reducible]` only changes transparency during relevant elaboration/instance unfolding. It adds no mathematical content, does not remove any hypotheses, and does not make the noncomputable choice constructive.

## 7. Exact central existence corollary

The inputs are, in the stated order: local `w`-presentability of `C`; `w`-smallness of `I`; two-out-of-three and retract stability of `W`; `hI : I.rlp ≤ W`; cobase-change and `w`-transfinite-composition stability of `T`; and finally `hW : SolutionSetConditionAt.{w} W I`. In particular, both closure hypotheses on `T` and the solution-set condition remain premises. This is not an unconditional existence theorem for every `W` with two-out-of-three.

Its conclusion has the exact nesting

```
∃ M : ModelCategory C,
  weakEquivalences_M = W ∧
  cofibrations_M     = I.rlp.llp ∧
  ∃ J, J.IsSmall.{w} ∧ J.rlp.llp = I.rlp.llp ⊓ W.
```

The explicit `@... M.categoryWith...` fields make these equalities statements about the particular witness `M`, not about an arbitrary pre-existing model-category instance on `C`. The small `J` is inside the outer `∃ M` and follows the two displayed field equalities. The conclusion does not name `J`, does not assert its uniqueness, and does not directly export `IsDenseBetween J I W`, `hJ`, or the fibration/trivial-fibration equations as conjuncts. Density and `J ≤ T` are used in the proof (and `J ≤ T` is also recoverable from `J ≤ J.rlp.llp = T`), but density is not part of this theorem's returned proposition. If consumers need density from the corollary alone, that is missing output API, not a reason to reinterpret the proposition.

Internally, item 5 constructs the small dense `J`; item 6 supplies the model-category witness; items 2–4 supply the required coproduct closure and the equality `J.rlp.llp = T`. There is no explicit coproduct-stability premise because local presentability supplies the coproducts and item 2 derives the property-level closure. There is no explicit accessibility hypothesis on `W`; neither the smallness of `I` nor the solution-set condition should be renamed “accessibility of `W`.” It would be overstrong to advertise an accessibility-free Smith theorem without retaining all the solution-set and closure hypotheses stated here.

The displayed corollary directly returns only the two class equalities and the existentially bundled small-`J` saturation equality. The fibration identification follows separately. From `J.rlp.llp = T`, orthogonality gives `J.rlp = T.rlp`; together with the model-category characterization of fibrations as maps with RLP against trivial cofibrations and `trivialCofibrations = T`, this yields

```
fibrations_M = T.rlp = J.rlp.
```

Likewise the model-category API and the weak-equivalence/cofibration equalities give `trivialCofibrations_M = T` and `trivialFibrations_M = I.rlp`. These are valid derived descriptions, but should not be misquoted as additional conjuncts syntactically returned by item 7.

The contrast with item 6 is exact: item 7 packages existence of `M` (and then of `J`) as a theorem; item 6 provides a named, noncomputably chosen `ModelCategory C` with public characterization lemmas.

## 8. Non-vacuity witnesses and their limits

- The discrete `Fin 2` density example is degenerate but valid: its only maps are the two identities, `J` consists of them, and squares can be factored through the intermediate map `i`. It shows that the new density definition is inhabited and exercises its introduction/elimination pattern, but gives no nontrivial example where the intermediate map differs from `i` or varies with the square.
- The `Type`-isomorphisms example gives a concrete instantiation of coproduct stability. It supports non-vacuity of that saturation API, but does not exercise a general non-isomorphism class or prove the other closure hypotheses for arbitrary examples.
- The `Type` example with `W = ⊤` and `I` the singleton containing `∅ → 1` produces a model-category witness whose weak-equivalence property is exactly `⊤`. This is a genuine non-vacuity check for the central construction in a special, very permissive weak-equivalence situation.

Together these examples discharge basic non-vacuity: the definitions and central existence statement are not supported only by empty types or uninstantiable hypotheses in every case. They do not establish computations of all lifting classes in unrelated examples, arbitrary-universe behavior beyond the instantiated universes, or the necessity/minimality of any hypothesis. No counterexamples are supplied showing what fails without smallness, local presentability, two-out-of-three, retract stability, `hI`, the solution-set condition, or the closure assumptions on `T`. Those remain formulation/necessity questions, not defects proved by the examples.

Finally, the quoted examples do not justify stronger claims of nondegenerate coverage for arbitrary `W`, accessibility of `W`, uniform or functorial density witnesses, or automatic saturation from item 5 alone. Such claims would need extra theorems or examples; they do not follow from this batch's stated API.
