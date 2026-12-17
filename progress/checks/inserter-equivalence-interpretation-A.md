# Literal interpretation of `TauCeti/CategoryTheory/Inserter/Algebra.lean`

## Scope and conclusion

This is a static semantic audit of the permitted Tau Ceti module and the repository-pinned Mathlib sources `CategoryTheory/Inserter/Basic.lean`, `CategoryTheory/Endofunctor/Algebra.lean`, and the relevant part of `CategoryTheory/Equivalence.lean`. I did not read the downstream file, roadmap/progress material, reports, logs, or another member's findings. I did not elaborate or build the module and make no compilation claim.

**Conclusion:** the module implements the intended ordinary-categorical statements, with the exact orientations, named equivalence data, four strict base equalities, and identity-on-carriers unit/counit formulas. I found no extra mathematical hypothesis, misplaced generic declaration, helper substituted for a target, or docstring contradiction. The Bool identity examples and negation morphism are mathematically justified by the exposed formulas below, but were not run.

The source has a `public section`; all 46 explicit declarations inventoried below are public. Both namespaces have exactly the ambient parameters

```lean
{C : Type u} [Category.{v} C] (T : C ⥤ C)
```

with further object/morphism arguments as shown. There are 23 declarations in each of `CategoryTheory.Endofunctor.Algebra` and `CategoryTheory.Endofunctor.Coalgebra`.

## 1. Ordinary categorical meaning

Let `I = 𝟭 C`. Pinned Mathlib defines an inserter object as a carrier `X.obj : C` and `X.hom : F.obj X.obj ⟶ G.obj X.obj`. An inserter morphism `f : X ⟶ Y` consists of `f.hom : X.obj ⟶ Y.obj` satisfying

```lean
F.map f.hom ≫ Y.hom = X.hom ≫ G.map f.hom.       (Inserter.comm)
```

The functor `Inserter.proj F G` sends `X` to `X.obj` and `f` to `f.hom`.

### Algebras: `Endofunctor.Algebra T ≌ Inserter T I`

Pinned Mathlib gives `A.a : C`, `A.str : T.obj A.a ⟶ A.a`, and, for `f : A ⟶ B`,

```lean
T.map f.f ≫ B.str = A.str ≫ f.f.                 (Algebra.Hom.h)
```

This is literally `Inserter.comm` for `F = T`, `G = I`, since `I.map f.f` is `f.f`. Consequently the public constructions are the identity on all mathematical data:

* `toInserter`: `A ↦ { obj := A.a, hom := A.str }` and `f ↦ { hom := f.f, comm := f.h }`.
* `ofInserter`: `X ↦ { a := X.obj, str := X.hom }` and `f ↦ { f := f.hom, h := f.comm }`.

No symmetry is used in either algebra map construction. The two object round trips are definitionally `A` and `X`; structure eta and the absence of non-proof object fields explain why no transports are needed. Morphism equality can be checked by the underlying carrier map and proof irrelevance.

### Coalgebras: `Endofunctor.Coalgebra T ≌ Inserter I T`

Pinned Mathlib gives `X.V : C`, `X.str : X.V ⟶ T.obj X.V`, and, for `f : X ⟶ Y`,

```lean
X.str ≫ T.map f.f = f.f ≫ Y.str.                 (Coalgebra.Hom.h)
```

For `Inserter I T`, however, `Inserter.comm` specializes to

```lean
f.hom ≫ Y.hom = X.hom ≫ T.map f.hom.              (I.map is the identity)
```

These equations are symmetric, not identical. The source handles them correctly:

* `toInserter.map`: `{ hom := f.f, comm := f.h.symm }`.
* `ofInserter.map`: `{ f := f.hom, h := f.comm.symm }`.

The objects are `{ obj := X.V, hom := X.str }` and `{ V := X.obj, str := X.hom }`. Each `.symm` goes in exactly the required direction; using an unmodified equation in either place would reverse the coalgebra compatibility condition. Again both object round trips are definitional identities.

## 2. Complete public declaration/API inventory

Below `A` abbreviates `CategoryTheory.Endofunctor.Algebra` and `K` abbreviates `CategoryTheory.Endofunctor.Coalgebra`. The signatures use the inherited `C`, category instance, and `T` above.

### 2.1 Named functors and their source definitions

| Declaration | Exact type | Source definition |
|---|---|---|
| `A.toInserter` (line 42) | `Algebra T ⥤ Inserter T (𝟭 C)` | `obj A := { hom := A.str }`; `map f := { hom := f.f, comm := f.h }` |
| `A.ofInserter` (48) | `Inserter T (𝟭 C) ⥤ Algebra T` | `obj X := { a := X.obj, str := X.hom }`; `map f := { f := f.hom, h := f.comm }` |
| `K.toInserter` (172) | `Coalgebra T ⥤ Inserter (𝟭 C) T` | `obj X := { hom := X.str }`; `map f := { hom := f.f, comm := f.h.symm }` |
| `K.ofInserter` (178) | `Inserter (𝟭 C) T ⥤ Coalgebra T` | `obj X := { V := X.obj, str := X.hom }`; `map f := { f := f.hom, h := f.comm.symm }` |

These are actual functors, not object-level bijections or existence statements. Their omitted functor-law fields are proved from equality of underlying maps; no additional law on `T` is introduced.

### 2.2 Object, morphism, and round-trip computation lemmas

All sixteen lemmas in this table are proved by `rfl` and tagged `@[simp]`.

| Algebra declaration and exact conclusion | Coalgebra declaration and exact conclusion |
|---|---|
| `A.toInserter_obj_obj (A : Algebra T)` (53): `((toInserter T).obj A).obj = A.a` | `K.toInserter_obj_obj (X : Coalgebra T)` (183): `((toInserter T).obj X).obj = X.V` |
| `A.toInserter_obj_hom (A)` (57): `((toInserter T).obj A).hom = A.str` | `K.toInserter_obj_hom (X)` (187): `((toInserter T).obj X).hom = X.str` |
| `A.toInserter_map_hom {A B} (f : A ⟶ B)` (61): `((toInserter T).map f).hom = f.f` | `K.toInserter_map_hom {X Y} (f : X ⟶ Y)` (191): `((toInserter T).map f).hom = f.f` |
| `A.ofInserter_obj_a (X : Inserter T I)` (66): `((ofInserter T).obj X).a = X.obj` | `K.ofInserter_obj_V (X : Inserter I T)` (196): `((ofInserter T).obj X).V = X.obj` |
| `A.ofInserter_obj_str (X)` (70): `((ofInserter T).obj X).str = X.hom` | `K.ofInserter_obj_str (X)` (200): `((ofInserter T).obj X).str = X.hom` |
| `A.ofInserter_map_f {X Y} (f : X ⟶ Y)` (74): `((ofInserter T).map f).f = f.hom` | `K.ofInserter_map_f {X Y} (f : X ⟶ Y)` (204): same conclusion |
| `A.ofInserter_toInserter_obj (A)` (79): `(ofInserter T).obj ((toInserter T).obj A) = A` | `K.ofInserter_toInserter_obj (X)` (209): `(ofInserter T).obj ((toInserter T).obj X) = X` |
| `A.toInserter_ofInserter_obj (X)` (84): `(toInserter T).obj ((ofInserter T).obj X) = X` | `K.toInserter_ofInserter_obj (X)` (214): `(toInserter T).obj ((ofInserter T).obj X) = X` |

Here `I` in the prose types denotes `𝟭 C`; the actual declarations spell it out. Together with structure constructors, `Hom.h`, `Inserter.Hom.comm`, `Algebra.ext`/`Coalgebra.ext`, and `Inserter.hom_ext`, these formulas provide complete introduction and consumption. Separate convenience lemmas for structure proofs are not necessary: one can rewrite the object/map fields and use the original `h` or `comm`, with the two coalgebra symmetries above. Nor are separately named full morphism-roundtrip equations necessary: extensionality followed by the map-field formulas proves them from equality of the underlying maps and proof irrelevance.

### 2.3 Genuine named natural isomorphisms

| Declaration | Exact type | Construction |
|---|---|---|
| `A.inserterUnitIso` (91) | `𝟭 (Algebra T) ≅ toInserter T ⋙ ofInserter T` | `NatIso.ofComponents (fun A ↦ Iso.refl A)`; naturality by `Hom.ext` and simplification of arbitrary `f` |
| `A.inserterCounitIso` (100) | `ofInserter T ⋙ toInserter T ≅ 𝟭 (Inserter T (𝟭 C))` | `NatIso.ofComponents (fun X ↦ Iso.refl X)`; naturality by `Inserter.hom_ext` and simplification |
| `K.inserterUnitIso` (221) | `𝟭 (Coalgebra T) ≅ toInserter T ⋙ ofInserter T` | same identity-component construction for coalgebras |
| `K.inserterCounitIso` (230) | `ofInserter T ⋙ toInserter T ≅ 𝟭 (Inserter (𝟭 C) T)` | same identity-component construction for inserters |

The naturality proofs quantify over an arbitrary morphism, not merely identities. At the carrier they reduce to the original underlying morphism composed with identities, because both functors preserve that underlying morphism.

The following eight `@[simp]` lemmas (all `rfl`) expose both hom and inverse components after projecting to `C`:

| Declaration | Exact conclusion |
|---|---|
| `A.inserterUnitIso_hom_app_f (A)` (107) | `((inserterUnitIso T).hom.app A).f = 𝟙 A.a` |
| `A.inserterUnitIso_inv_app_f (A)` (112) | `((inserterUnitIso T).inv.app A).f = 𝟙 A.a` |
| `A.inserterCounitIso_hom_app_hom (X)` (117) | `((inserterCounitIso T).hom.app X).hom = 𝟙 X.obj` |
| `A.inserterCounitIso_inv_app_hom (X)` (122) | `((inserterCounitIso T).inv.app X).hom = 𝟙 X.obj` |
| `K.inserterUnitIso_hom_app_f (X)` (237) | `((inserterUnitIso T).hom.app X).f = 𝟙 X.V` |
| `K.inserterUnitIso_inv_app_f (X)` (242) | `((inserterUnitIso T).inv.app X).f = 𝟙 X.V` |
| `K.inserterCounitIso_hom_app_hom (X)` (247) | `((inserterCounitIso T).hom.app X).hom = 𝟙 X.obj` |
| `K.inserterCounitIso_inv_app_hom (X)` (252) | `((inserterCounitIso T).inv.app X).hom = 𝟙 X.obj` |

### 2.4 The named `Equivalence` values and field projections

`A.inserterEquivalence` (129) has the exact type `Algebra T ≌ Inserter T (𝟭 C)` and literal fields

```lean
functor   := A.toInserter T
inverse   := A.ofInserter T
unitIso   := A.inserterUnitIso T
counitIso := A.inserterCounitIso T
```

`K.inserterEquivalence` (259) has type `Coalgebra T ≌ Inserter (𝟭 C) T` and the corresponding four `K` fields. Both prove `functor_unitIso_comp` by `Inserter.hom_ext`; the explicit comment says both factors reduce to carrier identities, then `change 𝟙 _ ≫ 𝟙 _ = 𝟙 _` and `simp`.

The actual named data are recoverable by eight `@[simp]` equalities, each proved by `rfl`:

* lines 141/271: `A/K.inserterEquivalence_functor`: `(inserterEquivalence T).functor = toInserter T`;
* lines 145/275: `A/K.inserterEquivalence_inverse`: `(inserterEquivalence T).inverse = ofInserter T`;
* lines 149/279: `A/K.inserterEquivalence_unitIso`: `(inserterEquivalence T).unitIso = inserterUnitIso T`;
* lines 153/283: `A/K.inserterEquivalence_counitIso`: `(inserterEquivalence T).counitIso = inserterCounitIso T`.

Thus this is not merely an `IsEquivalence` proposition, an existence corollary, or a natural isomorphism with the wrong source/target. Downstream rewriting through these four equalities exposes precisely the named functors and isomorphisms above.

### 2.5 All four strict base equalities

All are public lemmas proved by `rfl`:

| Declaration | Exact equality | Object/map calculation |
|---|---|---|
| `A.toInserter_comp_proj` (157) | `toInserter T ⋙ Inserter.proj T (𝟭 C) = forget T` | `A.a`, `f.f` on both sides |
| `A.ofInserter_comp_forget` (161) | `ofInserter T ⋙ forget T = Inserter.proj T (𝟭 C)` | `X.obj`, `f.hom` on both sides |
| `K.toInserter_comp_proj` (287) | `toInserter T ⋙ Inserter.proj (𝟭 C) T = forget T` | `X.V`, `f.f` on both sides |
| `K.ofInserter_comp_forget` (291) | `ofInserter T ⋙ forget T = Inserter.proj (𝟭 C) T` | `X.obj`, `f.hom` on both sides |

These are equalities of functors, stronger than natural isomorphisms over `C`. The diagrammatic order in each statement is also correct: forward first and then `proj`; inverse first and then `forget`.

## 3. Triangle-law audit

Pinned Mathlib's `Equivalence.functor_unitIso_comp` requires, for `F = e.functor`, `G = e.inverse`, `η = e.unitIso`, `ε = e.counitIso`, and each `X` in the source category,

```lean
F.map (η.hom.app X) ≫ ε.hom.app (F.obj X) = 𝟙 (F.obj X).
```

Here `η.hom.app X` is an identity and `F.map` preserves it; `ε.hom.app (F.obj X)` is also an identity. The source's carrier-level `change` therefore expresses the triangle exactly, with no `eqToHom`, `erw`, `HEq`, or transport repair.

Mathlib deliberately stores only this one triangle field. Its theorem `Equivalence.unit_inverse_comp` derives the other triangle,

```lean
η.hom.app (G.obj Y) ≫ G.map (ε.hom.app Y) = 𝟙 (G.obj Y),
```

from the existing fields and naturality/iso laws. It would be wrong to demand a second, separately assumed triangle premise. In this module that other triangle also computes directly to identities.

## 4. Concrete downstream witness, reconstructed only from the API

Take `C = Type 0` and `T = 𝟭 C`. Let

```text
A = (Bool, id_Bool)                    -- identity T-algebra
X = (Bool, id_Bool : Bool ⟶ T Bool)    -- identity T-coalgebra
n = Bool.not                           -- nonidentity in the base
```

The algebra and coalgebra have the expected inserter structures because `T Bool = Bool`. The same `n` is an endomorphism of either object:

* algebra: `T.map n ≫ id = id ≫ n`;
* coalgebra: `id ≫ T.map n = n ≫ id`;
* either inserter square after the indicated coalgebra symmetry is the same equality.

Both sides are simply `n`. It is genuinely nonidentity in the base since `n false = true`. The object/map formulas say that `toInserter` and `ofInserter` send this witness to the corresponding identity inserter object and keep its underlying morphism equal to `n`; round trips return exactly the original object. Unit/counit components have underlying `id_Bool`, not `n`.

Hence the examples are non-vacuous and exercise a nonidentity base morphism rather than merely checking identity morphisms. This is a mathematical check of validity from the public formulas, not a claim that a Lean example or the excluded downstream file was executed. The module itself contains no concrete example declaration, but its complete field/round-trip API is sufficient to express and consume these witnesses; no missing convenience lemma invalidates them.

## 5. Hypotheses, Q3, and necessity of target data

The only inputs are the category `C`, its `Category.{v} C` instance, and the endofunctor `T`. Neither namespace adds accessibility, smallness, limits/colimits, concreteness, presentability, monad/comonad structure, preservation laws, or any other condition. Universes `u` and `v` are ordinary universe parameters, not a smallness assumption. Object and morphism binders in lemmas are the data being computed, not optional global premises.

**Q3: declined.** There is no substantive optional premise to delete and test. The category instance and `T` belong to the very definitions of the categories and functors being compared; no concealed generalized hypothesis needs a necessity counterexample.

Separately, deleting parts of the *target data conditions* changes what is being defined even where Lean could infer some individual field:

* **Inverse functor omitted:** a forward functor alone does not specify an equivalence. The unique functor from a two-object discrete category to the terminal category is not an equivalence, although a functor back can be chosen by selecting an object.
* **Unit omitted:** with `C` discrete on `{0,1}`, `D` terminal, `F : C ⥤ D` unique and `G : D ⥤ C` selecting `0`, a counit exists because `G ⋙ F` is the identity on `D`; a unit `𝟭 C ≅ F ⋙ G` cannot exist because the latter is constant at `0` and there is no morphism `1 ⟶ 0`. Dropping the unit condition would therefore accept a non-equivalence.
* **Counit omitted:** reversing that pair, `F : 1 ⥤ 2` selecting `0` and `G : 2 ⥤ 1` unique, gives a unit but no counit `G ⋙ F ≅ 𝟭 2`: there is no morphism `0 ⟶ 1`. Both natural isomorphisms matter mathematically, regardless of automation for particular constructions.
* **Base conditions omitted:** an abstract equivalence need not be strictly over a base. For example, let the base and both total categories be a two-object discrete category, let both forgetful functors be the identity, and let the comparison swap the two objects. It is a self-inverse equivalence with identity unit/counit, but its composite with the base functor is the swap, not the identity forgetful functor. Thus equivalence does not imply the over-base condition. For the particular named constructions in this file, the four strict equations happen definitionally; deleting only their public lemma statements would hide a recoverable true fact rather than alter the functors, but would fail the requested public over-base API. Treating arbitrary equivalences as over-base without these conditions would be mathematically false.

## 6. Definitional reductions and documentation audit

The only non-explicit identifications needed to read the code are benign and determined by the pinned definitions:

1. `(𝟭 C).obj X` and `(𝟭 C).map f` reduce to `X` and `f`; this is why object literals infer their omitted `obj` fields and why algebra `h` needs no symmetry.
2. `Inserter.proj`, `Algebra.forget`, and `Coalgebra.forget` project to the carrier and underlying map; this gives the four `rfl` base equalities.
3. Structure eta and proof irrelevance give object/morphism extensionality. The object round trips contain no proof field transporting data and are `rfl`.
4. `Iso.refl` has identity hom and inverse; `NatIso.ofComponents` exposes those components. Naturality and the triangle consequently reduce to category identity/composition laws after applying the appropriate public extensionality lemma.

The triangle proof's comment documents its `change`; the unit/counit proofs use `Hom.ext` or `Inserter.hom_ext` rather than undocumented equality transports. The coalgebra `.symm` operations are visible in the two map definitions and are the only orientation changes.

The docstrings accurately describe the two object types, strict over-base behavior, identity-on-carrier unit/counit, and the named equivalence constructions. There is no accessibility or other unproved generalization claim in this module, no global instance declaration, and no accessibility-specific import. Its declarations are in the canonical generic inserter/algebra module, not in `Inserter/Accessible.lean`. No generic helper replaces either intended equivalence.

## 7. Pinned-Mathlib overlap check

The current pinned `Mathlib/CategoryTheory/Inserter/Basic.lean` explicitly has both TODO items:

```text
Link Inserter F (𝟭 C) with Endofunctor.Algebra F
Link Inserter (𝟭 C) F with Endofunctor.Coalgebra F
```

A content search of pinned Mathlib for `inserterEquivalence`, `inserterUnitIso`, `inserterCounitIso`, `toInserter`, and `ofInserter` returned no declarations. Searching category-theory sources for inserter/(co)algebra co-occurrences found those two TODO lines and no competing construction. Files mentioning `Inserter` under pinned `CategoryTheory` were only `Inserter/Basic.lean`, `Inserter/Accessible.lean`, and `Inserter/Limits.lean`. A file-level search of that whole pinned `Inserter` directory for `Endofunctor` or any of the five comparison names returned only the two TODO lines, so no such comparison occurs elsewhere in those three files.

This establishes no duplicate under those exact names and no other same-topic co-occurrence in the searched pinned sources; it is deliberately not a claim of absence from all possible formulations, external pull requests, or the rest of Tau Ceti. The new module directly discharges the two pinned TODOs without duplicating an already named Mathlib equivalence.
