# Literal interpretation of AL §5.1.2

## Scope and verdict

This is a source-only semantic comparison of:

- `TauCeti/CategoryTheory/Endofunctor/Pointed.lean`
- `TauCeti/CategoryTheory/Presentable/Equifier.lean`
- `TauCeti/CategoryTheory/Presentable/AlgebraEquifiers.lean`
- the checkout-pinned Mathlib files `CategoryTheory/Inserter/Basic.lean`, `CategoryTheory/Endofunctor/Algebra.lean`, and `CategoryTheory/Monad/Algebra.lean` under `.lake/packages/mathlib/Mathlib/`.

No compilation, build, scoped verification, external duplication search, or source edit is claimed or was performed.

**Verdict for the literal direction: faithful to targets A–D and F.** The four main definitions are actual categorical equivalences, not merely membership characterizations. The equified sides are genuine natural transformations with the right source and target functors. The two coalgebra morphism transfers have the required reversal. The raw structures and four equivalences use only the displayed category and data parameters. **Q3 / target E: `declined`** for the necessity and countermodel audit; no necessity is inferred from proof usage below.

Throughout, an inserter object is written `(X,a)`, an inserter morphism has underlying arrow `f : X ⟶ Y`, and composition is diagrammatic (`≫`). The pinned `Inserter.Hom.comm` is

```text
F.map f ≫ b = a ≫ G.map f
```

for `f : (X,a) ⟶ (Y,b)` in `Inserter F G`. The pinned `Monad.Algebra` fields are exactly `A : C`, `a : T.obj A ⟶ A`, `η_A ≫ a = 𝟙 A`, and `μ_A ≫ a = T.map a ≫ a`; its hom law is `T.map f ≫ B.a = A.a ≫ f`. The pinned comonad structure and hom law are the exact duals used below.

## 1. Generic equifier layer

`Equifier.lean:37–43` has universes `v v' u u' t` and only `{K : Type u} [Category.{v} K]`, `{L : Type u'} [Category.{v'} L]` as section data. It defines

```text
equifier φ ψ X       := φ.app X = ψ.app X
jointEquifier φ ψ X  := ∀ i, (φ i).app X = (ψ i).app X
```

for `φ ψ : F ⟶ G` and dependent families over an arbitrary `ι : Type t`. Thus the joint construction really is the existing arbitrary-index construction; `Bool` later is only an index with two inhabitants, not a smallness hypothesis.

The category used for either property is `ObjectProperty.FullSubcategory`. Consequently its morphisms are all ambient inserter morphisms between objects satisfying the property; there is no extra equation on morphisms. This is the ordinary full-subcategory interpretation of an equifier.

The public introduction/elimination API is present and has the literal statements:

- `mem_equifier_iff`, `mem_equifier`, `eq_of_mem_equifier`;
- `mem_jointEquifier_iff`, `mem_jointEquifier`, `app_eq_of_mem_jointEquifier`;
- `equifier_self`, `jointEquifier_self`, and `jointEquifier_unit` as basic computation/characterization lemmas.

The additional closure results have accurately scoped premises. `equifier_isClosedUnderIsomorphisms` uses naturality of both sides and cancellation along an isomorphism. `mem_equifier_of_isColimit` assumes preservation by the **source** functor `F`; it checks equality after precomposition with all preserved colimit legs. Dually, `mem_equifier_of_isLimit` assumes preservation by the **target** functor `G` and postcomposes with all preserved limit legs. The corresponding `IsClosedUnderColimitsOfShape` and `IsClosedUnderLimitsOfShape` instances assume exactly `PreservesColimitsOfShape J F` and `PreservesLimitsOfShape J G`, respectively. These are conditional closure theorems, not assertions that the equifier creates (co)limits, and none of their preservation assumptions leaks into A–D.

The examples at `Equifier.lean:186–230` provide downstream uses: transport of the identity-structure equation across an isomorphism, universal equifiers of identical transformations, computation of full-subcategory inclusion, a singleton joint equifier, and the pointwise fixed-point characterization for an endomorphism in `Type`. The module docstring explicitly defers presentability/accessibility and disclaims creation of limits or colimits; it does not advertise an unproved accessibility, isofibration, or completeness generalization.

## 2. Raw pointed and copointed structures (A)

`Pointed.lean:27–29` declares `universe v u` and only `{C : Type u} [Category.{v} C]`.

The structures are literally:

```text
PointedEndofunctor.Algebra (R : C ⥤ C) (η : 𝟭 C ⟶ R)
  obj  : C
  str  : R.obj obj ⟶ obj
  unit : η.app obj ≫ str = 𝟙 obj

CopointedEndofunctor.Coalgebra (L : C ⥤ C) (ε : L ⟶ 𝟭 C)
  obj    : C
  str    : obj ⟶ L.obj obj
  counit : str ≫ ε.app obj = 𝟙 obj
```

Their `Hom` structures contain only an underlying `f` and, respectively,

```text
comm : R.map f ≫ B.str = A.str ≫ f
comm : A.str ≫ L.map f = f ≫ B.str.
```

These agree both with the intended signs and with the pinned raw `Endofunctor.Algebra.Hom.h` and `Endofunctor.Coalgebra.Hom.h`. There is no multiplication, associativity/coassociativity, monad/comonad parameter, or extra law in either new structure.

The category instances use identity on the carrier and ordinary composition. In the pointed case, composition follows from `R.map_comp`, the second hom square, and reassociation of the first. In the copointed case the dual order is used. The category laws follow by `Hom.ext` from those of `C`. Public `id_f` and `comp_f` lemmas compute identity and composition by `rfl` in both categories.

The public forgetful functors `PointedEndofunctor.Algebra.forget R η` and `CopointedEndofunctor.Coalgebra.forget L ε` send objects to `obj` and morphisms to `f`; `@[simps]` supplies their object/map API. The `identity` constructions put `str := 𝟙 X` for the identity pointed/copointed endofunctor, with `identity_obj` and `identity_str` computation lemmas.

Each file section also has a concrete endomorphism of the identity structure on `ℤ`, with underlying function `n ↦ -n`. Its hom condition is immediate because the structure maps and endofunctor are identities; it is genuinely nonidentity (for example, it sends `1` to `-1`). These anonymous examples are non-vacuity tests, so their anonymity does not remove any requested exported construction.

## 3. Single-equifier identifications (B)

### 3.1 Pointed algebras

For `P := Inserter.proj R (𝟭 C)`, `unitEnd R η` is a natural transformation `P ⟶ P` with

```text
(unitEnd R η).app (X,a) = η_X ≫ a.
```

It is not just a family of arrows. For an inserter morphism `f : (X,a) ⟶ (Y,b)`, the inserter law is `R.map f ≫ b = a ≫ f` and naturality of `η` gives `f ≫ η_Y = η_X ≫ R.map f`. Hence the required naturality square is the ordinary calculation

```text
f ≫ η_Y ≫ b
  = η_X ≫ R.map f ≫ b
  = η_X ≫ a ≫ f.
```

This is exactly the three-step proof at `AlgebraEquifiers.lean:46–57`; associativity only changes parentheses.

`unitEquifier R η` is definitionally the single `equifier (unitEnd R η) (𝟙 _)`, not a membership surrogate. Its API (`unitEnd_app`, `mem_unitEquifier_iff`, `mem_unitEquifier`, and `unit_of_mem_unitEquifier`) reduces membership to exactly `η_X ≫ a = 𝟙 X`.

`toUnitEquifier` retains `(A.obj,A.str)` and uses `A.unit`; `ofUnitEquifier` retains `(X.obj.obj,X.obj.hom)` and eliminates the membership proof. On morphisms, the pointed hom law is already the inserter square, so no symmetry is needed in either direction. The public `toUnitEquifier_obj_obj`, `toUnitEquifier_obj_hom`, `toUnitEquifier_map_hom`, and the three corresponding `ofUnitEquifier` lemmas compute all non-proof data.

### 3.2 Copointed coalgebras

For `P := Inserter.proj (𝟭 C) L`, `counitEnd L ε : P ⟶ P` has component `a ≫ ε_X`. Here the inserter square is `f ≫ b = a ≫ L.map f`, while naturality of `ε` is `L.map f ≫ ε_Y = ε_X ≫ f`. Thus

```text
f ≫ b ≫ ε_Y
  = a ≫ L.map f ≫ ε_Y
  = a ≫ ε_X ≫ f,
```

which is precisely the supplied naturality argument at lines 217–230.

`counitEquifier L ε` is the single `equifier (counitEnd L ε) (𝟙 _)`; its public membership API gives exactly `a ≫ ε_X = 𝟙 X`.

The orientation audit is important. A copointed coalgebra hom has `a ≫ L.map f = f ≫ b`, whereas the inserter requires `f ≫ b = a ≫ L.map f`. Therefore `toCounitEquifier` correctly uses `f.comm.symm`. Conversely, `ofCounitEquifier` correctly uses `f.hom.comm.symm`, simplified only with `Functor.id_map`. Non-proof object and morphism computations are again exported by the six `toCounitEquifier_*` / `ofCounitEquifier_*` lemmas.

## 4. Exactly two pairs for monad algebras (C)

Write `P := Inserter.proj T.toFunctor (𝟭 C)`; the source writes the definitionally same functor as `(T : C ⥤ C)`. The dependent source/target families and sides are:

| `b` | source | target | left side | right side |
|---|---|---|---|---|
| `false` | `P` | `P` | `unitEnd T.toFunctor T.η` | `𝟙 P` |
| `true` | `P ⋙ T ⋙ T` | `P` | `algebraAssocLeft T` | `algebraAssocRight T` |

`algebraSource`, `algebraTarget`, `algebraEquifierLeft`, and `algebraEquifierRight` contain exactly these two pattern branches. `algebraEquifier T` is one `jointEquifier` of those two dependent pairs. At `(X,a)`, the `false` equation is `η_X ≫ a = 𝟙 X`; the `true` equation is `μ_X ≫ a = T.map a ≫ a`. No third pair is hidden in the arbitrary-index universal quantifier because the index is `Bool`.

The associativity sides are actual natural transformations. At `true`, the source maps `f` to `T.map (T.map f)` and the target maps it to `f`.

For `algebraAssocLeft`, naturality of `μ` and the inserter square give

```text
T.map (T.map f) ≫ μ_Y ≫ b
  = μ_X ≫ T.map f ≫ b
  = μ_X ≫ a ≫ f.
```

For `algebraAssocRight`, functoriality applied to the inserter square gives

```text
T.map (T.map f) ≫ T.map b ≫ b
  = T.map (T.map f ≫ b) ≫ b
  = T.map (a ≫ f) ≫ b
  = T.map a ≫ T.map f ≫ b
  = T.map a ≫ a ≫ f.
```

These are exactly the calculations at lines 396–434. Neither calculation assumes the equation being equified.

The public eliminators `unit_of_mem_algebraEquifier` and `assoc_of_mem_algebraEquifier` select `false` and `true`; `mem_algebraEquifier` proves the reverse by the exhaustive two-constructor `Bool` split; `mem_algebraEquifier_iff` states precisely the conjunction of the two pinned `Monad.Algebra` laws. The forward and inverse functors `toAlgebraEquifier` and `ofAlgebraEquifier` preserve carrier and structure map. On morphisms, `f.h` and `f.hom.comm` have the same orientation as the inserter square, so no reversal is appropriate. Their six object/structure/map computation lemmas are present.

## 5. Exactly two pairs for comonad coalgebras (C)

Write `P := Inserter.proj (𝟭 C) T.toFunctor`. The source/target table is:

| `b` | source | target | left side | right side |
|---|---|---|---|---|
| `false` | `P` | `P` | `counitEnd T.toFunctor T.ε` | `𝟙 P` |
| `true` | `P` | `P ⋙ T ⋙ T` | `coalgebraCoassocLeft T` | `coalgebraCoassocRight T` |

Thus `coalgebraEquifier T` is one joint equifier of exactly `a ≫ ε_X = 𝟙 X` at `false` and `a ≫ δ_X = a ≫ T.map a` at `true`, with arrows `X ⟶ X` and `X ⟶ T(T X)` respectively. This is exactly the pinned `Comonad.Coalgebra` field orientation.

The coassociativity naturality proofs are also semantically correct. For the left side, the inserter square and naturality of `δ` yield

```text
f ≫ b ≫ δ_Y
  = a ≫ T.map f ≫ δ_Y
  = a ≫ δ_X ≫ T.map (T.map f).
```

For the right side,

```text
f ≫ b ≫ T.map b
  = a ≫ T.map f ≫ T.map b
  = a ≫ T.map (f ≫ b)
  = a ≫ T.map (a ≫ T.map f)
  = a ≫ T.map a ≫ T.map (T.map f).
```

Again these use only functoriality, the inserter square, and naturality, not the coassociativity law being selected.

The public eliminators/introduction/iff at lines 715–752 give precisely counit and coassociativity. `toCoalgebraEquifier` uses `f.h.symm` because a coalgebra hom has `a ≫ T.map f = f ≫ b`, while `Inserter (𝟭 C) T` asks for the reverse. `ofCoalgebraEquifier` uses `f.hom.comm.symm` and `Functor.id_map`; this is the required dual reversal, not an accidental reuse of the algebra orientation. Six non-proof computation lemmas are exported.

## 6. Genuine equivalences and round trips (B–D)

Each target has a named forward functor, inverse functor, unit natural isomorphism, counit natural isomorphism, and packaged `Equivalence`:

| structure | forward / inverse | unit iso / counit iso | equivalence |
|---|---|---|---|
| pointed algebra | `toUnitEquifier` / `ofUnitEquifier` | `toOfUnitEquifierIso` / `ofToUnitEquifierIso` | `unitEquifierEquivalence` |
| copointed coalgebra | `toCounitEquifier` / `ofCounitEquifier` | `toOfCounitEquifierIso` / `ofToCounitEquifierIso` | `counitEquifierEquivalence` |
| monad algebra | `toAlgebraEquifier` / `ofAlgebraEquifier` | `toOfAlgebraEquifierIso` / `ofToAlgebraEquifierIso` | `algebraEquifierEquivalence` |
| comonad coalgebra | `toCoalgebraEquifier` / `ofCoalgebraEquifier` | `toOfCoalgebraEquifierIso` / `ofToCoalgebraEquifierIso` | `coalgebraEquifierEquivalence` |

The orientations are `𝟭 ≅ functor ⋙ inverse` for each unit and `inverse ⋙ functor ≅ 𝟭` for each counit. Every component is `Iso.refl`, and `NatIso.ofComponents` supplies genuine naturality data; the proofs reduce to hom-extensionality and the identity laws. The triangle fields in the four `Equivalence` structures likewise reduce to identity-on-carrier composites.

The identity carriers are legitimate because only proof fields are reconstructed:

- pointed round trips reconstruct `unit` from equifier membership;
- copointed round trips reconstruct `counit`;
- monad round trips reconstruct both `unit` and `assoc` from the two `Bool` components;
- comonad round trips reconstruct both `counit` and `coassoc`;
- counits on full-subcategory objects rebuild only the relevant membership proof.

Carriers, structure arrows, underlying morphisms, and inserter objects are retained unchanged. The laws and morphism-compatibility fields are propositions, so proof irrelevance identifies the rebuilt structures without `eqToHom`, `HEq`, or heterogeneous casts. No non-proof value is forgotten.

For ordinary consumption, every family also exports:

- `...Equivalence_functor`, `...Equivalence_inverse`, `...Equivalence_unitIso`, and `...Equivalence_counitIso`;
- a hom-component computation for each unit and counit, plus the packaged equivalence's unit/counit computation;
- strict forward compatibility `to... ⋙ property.ι ⋙ Inserter.proj = forget` and strict inverse compatibility `of... ⋙ forget = property.ι ⋙ Inserter.proj`, all by `rfl`.

Since unit and counit components also project to identity arrows in `C`, these witnesses really are equivalences over the base, not merely unrelated equivalences of categories. The identity `(co)monad` examples at lines 630–635 and 883–888 give concrete objects to which the last two equivalences can be applied.

## 7. Binders, exported data, hypotheses, and placement (F)

- The raw-structure and specialized-equivalence modules both use `{C : Type u} [Category.{v} C]` exactly. There are no hidden section variables such as accessibility, smallness, cardinal bounds, limits, concreteness, or preservation in the four equivalences. `R`, `η`, `L`, `ε`, and the `(co)monad` argument are explicit in the public specialized constructions; the raw hom/category namespaces make `R,η` or `L,ε` implicit only where their objects determine them.
- `(T : C ⥤ C)` is the pinned coercion to `T.toFunctor`, so it does not change the intended monad/comonad data. `Bool` lives at universe zero and is accepted by the arbitrary-index `jointEquifier`; this imposes no restriction on `C`.
- The raw structure constructors/projections, `@[ext]` hom structures, category instances, forgetful functors, and computation lemmas are public under the file's `public section`. Each equifier property has public introduction and elimination, not only an iff; both joint equifiers additionally expose separate elimination lemmas for each law.
- Generic raw structures are in `Endofunctor/Pointed.lean`, generic (joint) equifiers and their closure API are in `Presentable/Equifier.lean`, and only the specialized algebra identifications are in `Presentable/AlgebraEquifiers.lean`. The code uses, rather than redefines, `Inserter`, `Inserter.proj`, `ObjectProperty.FullSubcategory`, `Monad.Algebra`, and `Comonad.Coalgebra`. No shadowing or duplication appears among the inspected declarations; this is not a claim of an external/live-PR duplication audit.
- The helpers `unitEnd`, `counitEnd`, the associativity/coassociativity transformations, and the source/target families feed the four exported equivalences. None substitutes a conditional helper or a two-law membership iff for one of those target theorems.
- No existence corollary hides an unnamed construction, no global-instance failure is concealed, and no `llp_rlp` naming issue arises in these files.

## 8. Exact public API inventory

For completeness, the public computational names checked in the four families are as follows (all preceding `_obj_` / `_map_` lemmas are equalities by `rfl`, and the unit/counit lemmas compute underlying carrier arrows).

### Pointed family

```text
toUnitEquifier_obj_obj       toUnitEquifier_obj_hom       toUnitEquifier_map_hom
ofUnitEquifier_obj_obj       ofUnitEquifier_obj_str       ofUnitEquifier_map_f

toUnitEquifier_comp_forget   ofUnitEquifier_comp_forget
unitEquifierEquivalence_functor
unitEquifierEquivalence_inverse
unitEquifierEquivalence_unitIso
unitEquifierEquivalence_counitIso
toOfUnitEquifierIso_hom_app_f
ofToUnitEquifierIso_hom_app_hom
unitEquifierEquivalence_unit_app_f
unitEquifierEquivalence_counit_app_hom
```

### Copointed family

```text
toCounitEquifier_obj_obj       toCounitEquifier_obj_hom       toCounitEquifier_map_hom
ofCounitEquifier_obj_obj       ofCounitEquifier_obj_str       ofCounitEquifier_map_f

toCounitEquifier_comp_forget   ofCounitEquifier_comp_forget
counitEquifierEquivalence_functor
counitEquifierEquivalence_inverse
counitEquifierEquivalence_unitIso
counitEquifierEquivalence_counitIso
toOfCounitEquifierIso_hom_app_f
ofToCounitEquifierIso_hom_app_hom
counitEquifierEquivalence_unit_app_f
counitEquifierEquivalence_counit_app_hom
```

### Monad family

```text
algebraAssocLeft_app          algebraAssocRight_app
toAlgebraEquifier_obj_A       toAlgebraEquifier_obj_a       toAlgebraEquifier_map_hom
ofAlgebraEquifier_obj_A       ofAlgebraEquifier_obj_a       ofAlgebraEquifier_map_f

toAlgebraEquifier_comp_forget   ofAlgebraEquifier_comp_forget
algebraEquifierEquivalence_functor
algebraEquifierEquivalence_inverse
algebraEquifierEquivalence_unitIso
algebraEquifierEquivalence_counitIso
toOfAlgebraEquifierIso_hom_app_f
ofToAlgebraEquifierIso_hom_app_hom
algebraEquifierEquivalence_unit_app_f
algebraEquifierEquivalence_counit_app_hom
```

### Comonad family

```text
coalgebraCoassocLeft_app          coalgebraCoassocRight_app
toCoalgebraEquifier_obj_A         toCoalgebraEquifier_obj_a
toCoalgebraEquifier_map_hom
ofCoalgebraEquifier_obj_A         ofCoalgebraEquifier_obj_a
ofCoalgebraEquifier_map_f

toCoalgebraEquifier_comp_forget   ofCoalgebraEquifier_comp_forget
coalgebraEquifierEquivalence_functor
coalgebraEquifierEquivalence_inverse
coalgebraEquifierEquivalence_unitIso
coalgebraEquifierEquivalence_counitIso
toOfCoalgebraEquifierIso_hom_app_f
ofToCoalgebraEquifierIso_hom_app_hom
coalgebraEquifierEquivalence_unit_app_f
coalgebraEquifierEquivalence_counit_app_hom
```

The exact packaged target types are:

```text
unitEquifierEquivalence :
  PointedEndofunctor.Algebra R η ≌ (unitEquifier R η).FullSubcategory

counitEquifierEquivalence :
  CopointedEndofunctor.Coalgebra L ε ≌ (counitEquifier L ε).FullSubcategory

algebraEquifierEquivalence :
  T.Algebra ≌ (algebraEquifier T).FullSubcategory

coalgebraEquifierEquivalence :
  T.Coalgebra ≌ (coalgebraEquifier T).FullSubcategory
```

The strict compatibility lemmas have the following respective left/right composites, in exactly the source orientations:

```text
to... ⋙ property.ι ⋙ Inserter.proj = forget       (forward)
of... ⋙ forget = property.ι ⋙ Inserter.proj       (inverse)
```

Here `to...` / `of...`, `property`, and `forget` are the correspondingly named members of each row of the equivalence table above; these equalities are all proved by `rfl`.

## 9. Q3 / countermodels and necessity

**`declined`.** The literal audit above establishes structural fidelity only. It does not assess the constant-`true` nonunital associative example, the Bool-writer unital/nonassociative example, transfer through `Typeᵒᵖ`, a nonidentity witness for removing raw nonunital membership, or necessity/countermodels for structural and optional closure hypotheses. In particular, use of naturality, functoriality, or a preservation instance in a proof is not treated here as evidence that the corresponding assumption is logically necessary.
