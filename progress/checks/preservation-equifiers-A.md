# Literal mathematical interpretation: `preservation-equifiers-A`

## Verdict and scope

**Source-level verdict: semantically faithful to the requested final AL §1.2.1 and WFS §2.1.4 interfaces.** I found no wrong equifier carrier, reversed membership equation, hidden smallness premise on `jointEquifier`, confused lifting class, lost WFS conclusion, identification of the two small-object cardinals, or strengthening from filtered-colimit preservation to arbitrary-colimit preservation/creation.

This verdict concerns mathematical meaning and the literal current text of the three permitted modules. I did **not** compile, build, run a verifier, or inspect prior reports. Accordingly, nothing below independently certifies elaboration or downstream signatures. The word “example” below means an anonymous source-level `example`, not a compilation claim.

There are three minor qualifications, developed below: (1) the AL deferral docstring omits the word *presentability*; (2) generic colimit/accessibility lemmas in `AccessibleColimits.lean` are namespaced under `SmallObject.Functor`; and (3) the later AL closure/accessibility results and the optional one-step formula remain deferred, as they should be.

## 1. AL §1.2.1: objectwise simultaneous equations

### 1.1 Exact carriers and binders

`Equifier.lean:33-40` uses `K : Type u` with `Category.{v} K`, `L : Type u'` with `Category.{v'} L`, and arbitrary `F G : K ⥤ L`. The literal definition is

```lean
def equifier (φ ψ : F ⟶ G) : ObjectProperty K :=
  fun X ↦ φ.app X = ψ.app X
```

Thus an object `X` satisfies the property precisely when the two morphisms `F.obj X ⟶ G.obj X` in `L` are equal. This is not equality of objects, categories, functors, or natural transformations, and it adds no naturality/commutativity predicate at `X`.

`Equifier.lean:64-68` introduces a separate universe `t` and literally has

```lean
def jointEquifier {ι : Type t} {F G : ι → K ⥤ L}
    (φ ψ : ∀ i, F i ⟶ G i) : ObjectProperty K :=
  fun X ↦ ∀ i, (φ i).app X = (ψ i).app X
```

The binders permit a different parallel functor pair `(F i, G i)` at every index. There is no `Small`, cardinal bound, finiteness, nonemptiness, or uniform-functor premise. In particular, an empty index gives the universal property and an arbitrary large index is still accepted by the bare definition. The intended ordinary meaning is simultaneous component equality, not an equalizer in a category of categories.

### 1.2 Public API, orientation, and witnesses

The API is exported from the `public section` and states exactly the defining equations:

- `mem_equifier_iff` (`44-46`): `equifier φ ψ X ↔ φ.app X = ψ.app X`, with `X` explicit.
- `mem_equifier` (`49-51`): the introduction direction, with `X` implicit and hypothesis `φ.app X = ψ.app X`.
- `eq_of_mem_equifier` (`54-56`): the elimination direction, with `φ`, `ψ`, and `X` implicit.
- `mem_jointEquifier_iff` (`72-75`): `jointEquifier φ ψ X ↔ ∀ i, (φ i).app X = (ψ i).app X`.
- `mem_jointEquifier` (`78-81`): introduction from the whole family, with the correct binding of `X` before the family hypothesis.
- `app_eq_of_mem_jointEquifier` (`84-87`): elimination at a supplied `i`, returning `(φ i).app X = (ψ i).app X`.

All equality directions are `φ = ψ`, not the reverse. `equifier_self` (`59-62`) and `jointEquifier_self` (`90-94`) prove equality with `⊤`, hence every object is a witness on identical transformations. `jointEquifier_unit` (`97-104`) has the correct orientation

```lean
jointEquifier (F := fun _ : Unit ↦ F) (G := fun _ : Unit ↦ G)
  (fun _ ↦ φ) (fun _ ↦ ψ) = equifier φ ψ.
```

Both inclusions are proved: evaluate the joint condition at `()` for one direction, and ignore the unique `Unit` index for the other.

The identity examples at `107-122` give concrete non-vacuity for `F = G = 𝟭 K` and `φ = ψ = 𝟙 (𝟭 K)`: the single and constant-`Unit` joint properties are `⊤`. The inclusion example at `111-116` sends the tagged object `⟨X, h⟩` back to `X`. These examples are anonymous, so they are checks rather than named downstream theorems, but they are the requested witnesses.

### 1.3 Full subcategory and endomorphism fixed points

There is no bespoke equifier category or inclusion. The text uses `ObjectProperty.FullSubcategory` and `ObjectProperty.ι`. Current Mathlib defines the former as an object `X` with `P X`, with the induced-category morphisms, and defines `homMk` from an arbitrary ambient morphism. Mathlib records `ι.obj ⟨X,h⟩ = X` and `ι.map f = f.hom`. Consequently there is no additional equivariance condition on morphisms.

The algebra example at `126-141` uses precisely the natural transformation

```lean
({ app := fun A ↦ A.str
   naturality := fun _ _ f ↦ f.h } :
   Endofunctor.Algebra.forget (𝟭 (Type u)) ⟶
   Endofunctor.Algebra.forget (𝟭 (Type u)))
```

Current Mathlib defines an algebra morphism by `F.map f.f ≫ A₁.str = A₀.str ≫ f.f`; for `F = 𝟭 _` this is exactly the naturality equation of the displayed transformation. Its component at `A` is the actual structure map `A.str : A.a ⟶ A.a`. The example equifies this transformation with `𝟙 (forget _)`, at one algebra `A`, and proves the ordinary equivalence

$$A \in \operatorname{equifier}(\varphi,\mathrm{id}) \iff A.str = \operatorname{id}_{A.a} \iff \forall x:A.a,\ A.str(x)=x.$$

The proof explicitly changes morphism equality to `A.str = 𝟙 A.a`, then uses extensionality/congruence of functions in `Type`. It does not demand equality of objects in a category or equality of algebras. This is the standard fixed-point-set reading.

### 1.4 Duplicate and deferral audit

A scoped search of the available current Mathlib `CategoryTheory` sources found no `equifier`, `jointEquifier`, or `Equifier` declaration and no equalizer declaration in `CategoryTheory/ObjectProperty`. The nearby constructions are not semantic duplicates:

- `Limits.equalizer` and `Types.equalizerIso` concern equalizer objects/subtypes of pairs of morphisms, not this `ObjectProperty K`.
- `Subfunctor.equalizer` constructs a subfunctor by selecting elements satisfying a pointwise equation; its carrier and role differ from an object property on `K`.
- `NatTrans.Equifibered` is a `MorphismProperty` on natural transformations asserting that naturality squares are pullbacks. It is unrelated to equifying two transformations.

This is a scoped duplicate check, not a claim based only on similarity of names.

The module docstring explicitly disclaims repleteness, limit/colimit closure, and accessibility, and no such theorem occurs in the file. **Documentation shortfall:** it does not explicitly name *presentability* in that deferral list, although the requested checklist includes presentability among later targets. This is only a docstring omission; no unproved presentability assertion is made. No structural bare-definition premise requires a Q3 necessity justification.

## 2. WFS §2.1.4: exact final interfaces

Throughout this section, `C : Type u` has `Category.{v} C`; all named cardinals and final sizes use universe `w`.

### 2.1 Named factorization and its middle functor

`AccessibleFactorization.lean:458-464` defines, in `CategoryTheory.MorphismProperty`,

```lean
noncomputable def llpRlpFactorizationData (I : MorphismProperty C)
    [IsLocallyPresentable.{w} C] [I.IsSmall.{w}] :
    FunctorialFactorizationData I.rlp.llp I.rlp
```

It locally installs `HasSmallObjectArgument.{w} I` and regularity of `I.smallObjectκ`, then returns `SmallObject.functorialFactorizationData I I.smallObjectκ`. The lower-camel name and `llpRlp` prefix therefore really mean `I.rlp.llp`, in agreement with the mandated `llp_rlp` convention.

The necessary `change` step at `479-481` unfolds the named datum and Mathlib's `Z` object/map fields to the intended middle functor

```lean
iteration I I.smallObjectκ ⋙ Arrow.leftFunc.
```

Mathlib's `SmallObject.obj` is the left object of the iterated arrow and `objMap` is the corresponding left-projection map, so this is a definitional exposure of the named data, not a replacement by a different factorization.

### 2.2 The three requested conclusions

The source has the exact requested shapes:

1. **`llp_rlpFactorizationData_Z_isCardinalAccessible`** (`470-481`). Premises are `[IsLocallyPresentable.{w} C]`, `[I.IsSmall.{w}]`, `κ : Cardinal.{w}`, `[Fact κ.IsRegular]`, and the **two separate** typeclass-family premises

   ```lean
   [∀ f : I.toSet, IsCardinalPresentable f.val.left κ]
   [∀ f : I.toSet, IsCardinalPresentable f.val.right κ]
   ```

   Its conclusion is `(llpRlpFactorizationData I).Z.IsCardinalAccessible κ`, not a mere existential accessibility assertion.

2. **`exists_llp_rlpFactorizationData_isCardinalAccessibleZ`** (`486-492`). Under the same premises its literal conclusion is

   ```lean
   ∃ F : FunctorialFactorizationData I.rlp.llp I.rlp,
     F.Z.IsCardinalAccessible κ
   ```

   and its witness is literally `llpRlpFactorizationData I`, paired with the preceding named theorem. This is a direct corollary, not an unnamed or differently lifted factorization.

3. **`llp_rlpFactorizationData_Z_preservesFilteredColimitsOfSize`** (`497-503`). It retains local presentability and smallness and assumes left and right presentability at `Cardinal.aleph0.{w}` separately. Its exact conclusion is

   ```lean
   PreservesFilteredColimitsOfSize.{w, w} (llpRlpFactorizationData I).Z.
   ```

There is no explicit final `HasSmallObjectArgument`, `OrderBot`, coproduct-stability, global category-accessibility, uniform-cardinality, or extra class-accessibility binder. The local `let` instances used to instantiate the constructor are implementation prerequisites, not hidden logical premises of these theorem statements. Local presentability supplies the auxiliary local-smallness and colimit conditions used by the helpers.

The iteration cardinal and accessibility cardinal remain independent: the general iteration helper calls them `κ` and `κ'`; the finale instantiates them with `I.smallObjectκ` and the user's `κ`. No equality or comparison between them is assumed or concluded.

### 2.3 Earlier §2.1.3 APIs are retained

The current text also retains all three intended earlier results:

- the named datum `llpRlpFactorizationData` above;
- `llp_rlpFactorizationData_Z_isAccessible` (`527-532`), giving `(llpRlpFactorizationData I).Z.IsAccessible.{w}`;
- `exists_llp_rlpFactorizationData_isAccessibleZ` (`536-539`), giving `∃ F : FunctorialFactorizationData I.rlp.llp I.rlp, F.Z.IsAccessible.{w}` with the same named witness.

The supporting uniform-cardinal theorem `exists_isCardinalAccessible_llp_rlpFactorizationData_Z` (`507-523`) does not replace or weaken these conclusions. It chooses a regular cardinal making the category accessible and all generator endpoints presentable, then applies the same iteration argument.

## 3. Helper semantics and the iteration proof

### 3.1 Arrow presentability and projection accessibility

At `65-68`, `isCardinalPresentable_arrowMk` directly applies

```lean
Comma.isCardinalPresentable_mk (F₁ := 𝟭 C) (F₂ := 𝟭 C) f.
```

Current Mathlib's `Comma.isCardinalPresentable_mk` requires relevant filtered colimits in the two source categories, accessibility of the base functors, presentability of both objects, and preservation of presentable objects by the first base functor. Identity functors discharge the latter functor conditions. It does **not** require global accessibility of `C`; the mathematically used new input is the existence of the relevant filtered colimits together with the two endpoint-presentability hypotheses. The source section also has local-smallness context for the representable/square construction, but there is no global-base-accessibility premise in this arrow-presentability step.

For projections, current Mathlib's weaker `Comma.fst`/`Comma.snd` accessibility instances assume the first base functor is accessible and the two source categories have the relevant filtered colimits. With both base functors equal to `𝟭 C`, these reduce to conditions supplied by local presentability. `AccessibleFactorization.lean:339-342`, `359-363`, and `438-442` install these as local `let _` accessibility facts for `Arrow.leftFunc` and `Arrow.rightFunc`. Thus no stronger global `Arrow` projection-accessibility instance, requiring `IsCardinalAccessibleCategory C κ`, is inserted into the final conclusions. The separate global `arrow_locallySmall` and pointwise `arrow_hasColimitsOfSize` declarations concern different structures and are not invented projection-accessibility instances.

Provenance qualification: the local Mathlib source snapshot did not contain `Presentable/Comma.lean`; I checked these two APIs against current upstream Mathlib source. This does not amount to repository signature verification.

### 3.2 Generic pointwise-colimit argument

`AccessibleColimits.lean:38-122` constructs the canonical interchange isomorphism and identifies its inverse with `colimit.post`. Mathematically, for `F : K ⥤ D ⥤ E` and `G : J ⥤ D`, it uses

$$(\operatorname{colim} F)(\operatorname{colim} G)
 \cong \operatorname{colim}_{k}\operatorname{colim}_{j}F_k(G_j)
 \cong \operatorname{colim}_{j}(\operatorname{colim}F)(G_j),$$

where the first preservation step uses that every `F.obj k` preserves the colimit of `G`, and the remaining steps use pointwise colimits/Fubini. At `111-130`, this yields accessibility of `colimit F`, and then of any cocone point with a supplied `IsColimit`, from vertexwise accessibility.

The explicit helper premises `[HasColimitsOfShape K E]` and `[HasColimitsOfSize.{w,w} E]` are real conditions of these conditional helpers. They are not smuggled into the final WFS signatures: in the application, local presentability supplies the required small colimits in `C`, and arrow/functor categories receive them pointwise.

**Namespace qualification:** these generic declarations occur inside `namespace SmallObject`, so their names are `CategoryTheory.SmallObject.Functor.colimitPostIso`, `...isCardinalAccessible_colimit`, etc. They live in the reusable `Presentable.AccessibleColimits` module and are not duplicated in the factorization file, but the `SmallObject.Functor` namespace is an organizational qualification, not part of their mathematical content. A scoped Mathlib search found no same-named generic duplicate in the available source.

### 3.3 All three iteration cases

`isCardinalAccessible_iterationFunctor_obj` (`394-420`) proves accessibility of the **full arrow endofunctor at every stage**, rather than proving only a left-projection shortcut:

- **Minimum/identity:** at `j = ⊥`, it uses `iterationFunctorObjBotIso` to identify the stage with `𝟭 (Arrow C)`, which is accessible.
- **Successor/full composition:** it uses `iterationFunctorObjSuccIso` to identify the successor stage with `(iterationFunctor I κ).obj j ⋙ functor I.homFamily`. The induction hypothesis and `isCardinalAccessible_oneStep` give accessibility of the full composite.
- **Successor-limit/pointwise colimit:** it forms the explicitly restricted prior-stage cocone `(Set.principalSegIio j).cocone`, supplies vertexwise accessibility by the induction hypothesis, and applies `Functor.isCardinalAccessible_of_isColimit` to the well-order-continuity colimit witness. Since these are colimits in a functor category, their pointwise-colimit interpretation is the one supplied by the preceding module.

`isCardinalAccessible_iteration` (`423-433`) then applies the same cocone argument to the full iteration. Only after that does `isCardinalAccessible_iterationCompLeft` (`436-442`) compose with the locally accessible left projection. The one-step full-endofunctor proof (`357-375`) likewise combines its accessible left projection with the definitionally unchanged right projection and `Comma.fstSndJointlyReflectColimit`; it does not assert creation of colimits by `Z`.

The cardinal/accessibility statement is preservation of filtered colimits of the relevant cardinal and size. `Functor.IsCardinalAccessible` in current Mathlib is literally a class of `PreservesColimitsOfShape J F` for small `κ`-filtered `J`; it is not a creation predicate.

### 3.4 Finale rewrite direction and universe

Current Mathlib `Presentable/Finite.lean:40-43` states

```lean
Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize {F : C ⥤ D} :
  IsFinitelyAccessible.{w} F ↔ PreservesFilteredColimitsOfSize.{w, w} F
```

and `IsFinitelyAccessible.{w} F` is an abbreviation for `IsCardinalAccessible.{w} F ℵ₀`. Therefore the source's `rw [← ...]` at `502` changes the preservation goal into `IsCardinalAccessible ℵ₀`, which is exactly the theorem supplied at `503`. Both parameters of `PreservesFilteredColimitsOfSize` remain `w`; no universe is silently widened. The result says preservation of filtered colimits of size `w`, not all colimits and not creation.

## 4. Concrete non-vacuity and deferrals

`emptyToUnitMorphismProperty` (`543-546`) is `ofHoms` on a `PUnit`-indexed family whose one map is the empty function `PEmpty ⟶ PUnit` in `Type w`. Since `ofHoms` is the inductive property generated by exactly these listed maps (without taking an isomorphism closure), every member of its `toSet` has the displayed source and target. The local source and target instances (`554-568`) use `Types.isCardinalPresentable_iff Cardinal.aleph0` and finiteness, so ordinary mathematics gives cardinalities `0 < ℵ₀` and `1 < ℵ₀` for the two endpoints. The generic `ofHoms` smallness instance applies to the singleton index.

The source contains both an example concluding `IsAccessible.{w}` for the named `Z` (`572-573`) and one concluding the exact `PreservesFilteredColimitsOfSize.{w,w}` statement (`575-579`). The endpoint and smallness witnesses are `local instance`s, so these are non-vacuity checks, not an exported reusable instance library. I express no independent judgment that they compile; that validation belongs to the coordinator.

The docstring at `570-571` explicitly says the optional one-step middle-object formula `X ⊔ Y` is not formalized. No such formula should be inferred from accessibility of the full small-object construction. Likewise, AL repleteness, closure, and accessibility are deferred, and presentability should also be understood as deferred despite its omission from that one sentence.

## 5. Q3: hypotheses versus necessity

The following are ordinary-math observations about the **existential** conclusions, not alternative ways to evaluate the named constructor without its instances.

- **Smallness is sufficient, not necessary.** On a fixed `Type` universe, the class `I` of all maps is not small. Yet every map has LLP against bijections, and maps with RLP against every map are precisely bijections (isomorphisms): RLP against the map itself produces the two inverse identities. Hence `I.rlp.llp` is all maps and `I.rlp` is bijections. Factor `f : X → Y` as `f ≫ id_Y`, with middle object `Y`. Functorially this uses `Z = Arrow.rightFunc`; the right projection of arrows in `Type` preserves filtered colimits (they are computed pointwise), so it is accessible. This does not remove the `[I.IsSmall]` requirement from `llpRlpFactorizationData I`.

- **Local presentability is sufficient, not necessary for existence.** For the empty category, the arrow category is empty, so the fields and lifting-class conditions of `FunctorialFactorizationData` are vacuous and an empty-to-empty middle functor is `κ`-accessible vacuously (filtered indexing categories are nonempty). But the empty category has no initial object, hence is not cocomplete and not locally presentable. Again, this does not let one synthesize the named constructor's omitted local-presentability instance.

- **Left and right endpoint presentability:** the source uses both as hypotheses but gives no argument that either is logically necessary for the existential or named-data accessibility conclusion. This literal-signature direction supplies no necessity countermodel for them. Accordingly, their Q3 necessity question is **explicitly declined**, not resolved by calling proof dependency “necessity.”

No corresponding necessity burden applies to the AL definitions: their only premises are the categories, functors, natural transformations, and the unconstrained index needed to state the structural equations.
