# Independent interpretation: endofunctor (co)algebras as inserters

## Scope and conclusion

This is a source-level, ordinary-categorical audit of
`TauCeti/CategoryTheory/Inserter/Algebra.lean`, using the repository's pinned
Mathlib sources for `CategoryTheory/Inserter/Basic.lean`,
`CategoryTheory/Endofunctor/Algebra.lean`, and the relevant `Equivalence`
definition and laws. No downstream file, roadmap, proof-author material, or other swarm findings
was used. No compilation or build verification is claimed.

**Conclusion: the module faithfully implements the intended target, with no additional
mathematical premises found.** In fact, its two comparisons are identity-on-data isomorphisms of
categories packaged as half-adjoint equivalences. The public API exposes the actual named functors
and natural isomorphisms, strict equalities over the base, and identity-on-carriers formulas. The
coalgebra equation symmetries are correct. The Boolean identity examples and negation morphism are
valid uses of this API, although their separate file was not inspected or run.

Throughout, composition is written in Lean's diagrammatic order: `f ≫ g` means first `f`, then
`g`. Let `C` be an arbitrary category and `T : C ⥤ C` an arbitrary endofunctor.

## Ordinary mathematical reconstruction

For parallel functors `F,G : C ⥤ D`, pinned Mathlib defines an object of `Inserter F G` as a pair

```text
(X : C, h : F(X) ⟶ G(X)),
```

and a morphism `k : (X,h_X) ⟶ (Y,h_Y)` as a base morphism `k : X ⟶ Y` satisfying

```text
F.map k ≫ h_Y = h_X ≫ G.map k.                                      (I)
```

The projection `Inserter.proj F G` sends `(X,h)` to `X` and a morphism to its underlying `k`.
The identity functor `𝟭 C` is definitionally the identity on objects and morphisms.

Pinned Mathlib defines:

* an object of `Endofunctor.Algebra T` as `(A : C, s : T(A) ⟶ A)`;
* an algebra morphism `f : (A,s_A) ⟶ (B,s_B)` by
  `T.map f.f ≫ s_B = s_A ≫ f.f`;
* an object of `Endofunctor.Coalgebra T` as `(V : C, s : V ⟶ T(V))`;
* a coalgebra morphism by `s_X ≫ T.map f.f = f.f ≫ s_Y`.

The forgetful functors return exactly the carriers and underlying base morphisms.

Thus the intended equivalences are not deep existence theorems: the two structures on each side
are literally the same carrier, the same structure arrow, and the same underlying morphisms, with
proof fields identified by proof irrelevance. The source chooses formulations that make the object
round trips definitional, avoiding transports, `eqToHom`, `HEq`, or case-split repairs.

## Audit 1: algebras and `Inserter T (𝟭 C)`

For an inserter object in `Inserter T (𝟭 C)`, condition `(I)` specializes to

```text
T.map k ≫ h_Y = h_X ≫ k,
```

because `(𝟭 C).map k` is definitionally `k`. This is exactly the algebra morphism condition.
The structure-arrow types also agree definitionally:
`h_X : T.obj X.obj ⟶ X.obj`, while `A.str : T.obj A.a ⟶ A.a`.

The public functors implement precisely this identification:

* `Algebra.toInserter T` uses `obj A := { hom := A.str }` and
  `map f := { hom := f.f, comm := f.h }`;
* `Algebra.ofInserter T` uses `obj X := { a := X.obj, str := X.hom }` and
  `map f := { f := f.hom, h := f.comm }`.

No equation is reversed and no extra preservation, finiteness, or accessibility condition enters.
Functoriality is just preservation of the same underlying identities and composites; the omitted
proof fields are propositions and do not alter the mathematical data.

## Audit 2: coalgebras and `Inserter (𝟭 C) T`

For `Inserter (𝟭 C) T`, condition `(I)` specializes to

```text
k ≫ h_Y = h_X ≫ T.map k.                                             (CI)
```

For a coalgebra morphism `f : X ⟶ Y`, Mathlib instead stores

```text
X.str ≫ T.map f.f = f.f ≫ Y.str.                                     (CH)
```

After identifying `h_X = X.str`, `h_Y = Y.str`, and `k = f.f`, `(CH).symm` is exactly `(CI)`.
The source is therefore correct in both directions:

* `Coalgebra.toInserter T` sets `comm := f.h.symm`;
* `Coalgebra.ofInserter T` sets `h := f.comm.symm`.

These uses of `.symm` interchange only the two sides of an equality. They do **not** reverse either
composite. In particular, the inserter square is `f.hom ≫ Y.hom = X.hom ≫ T.map f.hom`, and the
coalgebra square is its symmetric equality, exactly as intended. On arbitrary noncommutative
hom-sets, changing composition order would be a different and generally ill-typed assertion; no
such change occurs here.

## Audit 3: round trips, genuine natural isomorphisms, and base triangles

### Definitional round trips

All four public object-round-trip lemmas are proved by `rfl`:

```text
ofInserter (toInserter A) = A          (algebras)
toInserter (ofInserter X) = X          (algebra-side inserters)
ofInserter (toInserter X) = X          (coalgebras)
toInserter (ofInserter Y) = Y          (coalgebra-side inserters)
```

These are equalities of the full structured objects, not merely of their carriers. This explains
why `Iso.refl` has the required unit/counit component types without a transport. The exposed field
lemmas also compute the carrier, structure arrow, and underlying map in both directions.

### Actual named equivalence data

For both algebras and coalgebras, the source defines:

* public forward and inverse functors `toInserter` and `ofInserter`;
* `inserterUnitIso : 𝟭 _ ≅ toInserter T ⋙ ofInserter T`;
* `inserterCounitIso : ofInserter T ⋙ toInserter T ≅ 𝟭 _`;
* `inserterEquivalence` as an actual `Equivalence` structure containing those four named values.

The unit and counit are built with `NatIso.ofComponents (fun _ ↦ Iso.refl _)`. Hence they are
genuine natural isomorphisms, including inverse components and naturality, not mere existence
statements, pointwise isomorphisms without naturality, or unrelated natural-isomorphism triangles.
The field-bridge lemmas `inserterEquivalence_functor`, `_inverse`, `_unitIso`, and `_counitIso` are
all `rfl` in both namespaces, so downstream users can recover and compute with the named data.

### Internal adjoint triangle and the other triangle

Pinned Mathlib's `Equivalence.functor_unitIso_comp` requires, for `E : C ≌ D`,

```text
E.functor.map (E.unitIso.hom.app X) ≫ E.counitIso.hom.app (E.functor.obj X)
  = 𝟙 (E.functor.obj X).
```

The source supplies this field directly in each equivalence. Both factors are identity morphisms
on the appropriate inserter object, and the displayed comments explain the explicit reduction to
`𝟙 _ ≫ 𝟙 _ = 𝟙 _`.

No second, separately declared triangle premise is needed. Mathlib's theorem
`Equivalence.unit_inverse_comp` derives

```text
E.unitIso.hom.app (E.inverse.obj Y) ≫
  E.inverse.map (E.counitIso.hom.app Y) = 𝟙 (E.inverse.obj Y)
```

from the stored triangle and the natural-isomorphism laws. It would be incorrect to demand another
constructor field for this derivable triangle.

### The four strict base-functor equalities

The source exposes exactly the four intended strict equalities, all by `rfl`:

```text
Algebra.toInserter T ⋙ Inserter.proj T (𝟭 C) = Algebra.forget T
Algebra.ofInserter T ⋙ Algebra.forget T = Inserter.proj T (𝟭 C)
Coalgebra.toInserter T ⋙ Inserter.proj (𝟭 C) T = Coalgebra.forget T
Coalgebra.ofInserter T ⋙ Coalgebra.forget T = Inserter.proj (𝟭 C) T.
```

On objects and morphisms these say, respectively, that the carrier and underlying base morphism
are unchanged. These equalities are stronger than natural isomorphism over `C` and use no
uniqueness or extensionality premise.

### Unit/counit projection formulas and the four triangles over the base

The eight public component-field lemmas compute both hom and inv components:

| comparison | unit hom/inv under forget | counit hom/inv under projection |
|---|---|---|
| algebra | `𝟙 A.a` | `𝟙 X.obj` |
| coalgebra | `𝟙 X.V` | `𝟙 X.obj` |

Consequently the forward and inverse triangles for each of the two equivalences project to the four
base computations

```text
𝟙 A.a ≫ 𝟙 A.a = 𝟙 A.a       (algebra, forward)
𝟙 X.obj ≫ 𝟙 X.obj = 𝟙 X.obj (algebra, inverse)
𝟙 X.V ≫ 𝟙 X.V = 𝟙 X.V       (coalgebra, forward)
𝟙 X.obj ≫ 𝟙 X.obj = 𝟙 X.obj (coalgebra, inverse).
```

The two inverse-triangle assertions come from `Equivalence.unit_inverse_comp`; they need not be
redundant separate fields. Thus both readings of “base triangles”—the four strict functor
comparisons and the forward/inverse triangle computations—are covered by the public data.

## Audit 4: computational API and the Boolean downstream witnesses

The module provides all of the following publicly:

1. object and morphism constructors/consumers through `toInserter` and `ofInserter`;
2. carrier/structure/map field formulas for both functors;
3. full object-round-trip equalities in both directions;
4. unit/counit hom and inv field formulas;
5. named unit/counit natural isomorphisms and the containing equivalence;
6. strict comparison with forgetful/projection functors.

This is a complete characterization and consumption API. Additional convenience lemmas such as a
separately named equality of an entire unit component with `𝟙 _`, or simp lemmas for every
possible projection of a composed functor, would be optional: the existing `Iso.refl` definitions,
field formulas, extensionality lemmas, and strict functor equalities already determine those
facts. Their absence is not a semantic defect.

### Explicit non-vacuity check from the API alone

Take `C = Type`, `T = 𝟭 Type`, and let `n : Bool ⟶ Bool` be Boolean negation. Define the identity
algebra and identity coalgebra

```text
A = (Bool, 𝟙 Bool : (𝟭 Type).obj Bool ⟶ Bool),
X = (Bool, 𝟙 Bool : Bool ⟶ (𝟭 Type).obj Bool).
```

The same `n` is a morphism `A ⟶ A` and `X ⟶ X`, since the required equations reduce respectively to

```text
(𝟭 Type).map n ≫ 𝟙 Bool = 𝟙 Bool ≫ n
𝟙 Bool ≫ (𝟭 Type).map n = n ≫ 𝟙 Bool.
```

Both are just `n = n`. This is a genuinely nonidentity base morphism because `n false = true`.
Under `toInserter`, its inserter `hom` is `n`; under `ofInserter`, its underlying `f` is again `n`.
The object round trips return the original identity algebra/coalgebra, the strict base equalities
send the morphism to `n`, and all unit/counit components project to `𝟙 Bool`.

Thus the described Boolean identity algebra/coalgebra and Boolean-negation examples are
mathematically meaningful and exercise a nonidentity public map computation, rather than merely
checking an identity morphism. This conclusion is derived from the module API and pinned
definitions; the separate downstream source was not read, and no example was elaborated or run.

## Audit 5: hypotheses, hidden premises, and why the required data is not redundant

The only parameters are `{C : Type u}`, `[Category.{v} C]`, and `T : C ⥤ C`, exactly as intended.
There is no accessibility, smallness, completeness, concreteness, presentability, inhabitedness,
monadicity, limit-preservation, or extra endofunctor-law assumption. Ordinary functor laws for
`T` are part of the given endofunctor, not an added hypothesis. Universe parameters are unconstrained
apart from the displayed category instances.

**Q3 necessity: `declined`.** There are no substantive optional premises whose necessity needs an
individual counterexample. The category instance and `T` are the intended primitives defining the
very categories under comparison, not optional assumptions smuggled in to make a proof work.

### Why deleting equivalence data would fail the target as a definition

* **Inverse functor.** A bare forward functor is not an equivalence specification. For example,
  the functor from the terminal category to a discrete two-object category selecting one object
  has no categorical inverse at all. In this particular module the inverse is easy to describe,
  but the target explicitly requires it as public named computational data; an assertion that some
  inverse exists would not expose the required `Equivalence` value.
* **Unit and counit.** Even a pair of functors is insufficient. With the same terminal/discrete
  two-object example, the unique reverse functor makes one composite equal to the identity on the
  terminal category, but the other composite is constant at the selected object. There is no
  natural isomorphism from that constant functor to the identity on the discrete two-object
  category. More generally, existence of some unit/counit cannot replace the actual named natural
  isomorphisms and their component computation rules required here.
* **Strict base comparisons.** An abstract equivalence need not commute with the chosen functors to
  the base. Let the base be the discrete category on `{0,1}` and `T = 𝟭 _`. Swapping `0` and `1`
  lifts to an automorphism of the corresponding inserter category. Postcomposing the forward
  comparison with this swap and precomposing the inverse with its inverse still gives an
  equivalence, even with identity unit/counit, but composites with projection are changed by the
  nonidentity base swap. Hence categorical equivalence alone does not imply the four strict
  over-base equalities.
* **Identity projection of unit/counit.** Even with the original identity-on-data functors, natural
  isomorphisms need not project to identities. For example, take the base to be `AddCommGrp` and
  `T = 𝟭 _`. On every algebra or corresponding inserter object, negation is an automorphism: any
  additive structure map satisfies `s(-x) = -s(x)`, and negation is natural in additive morphisms.
  Taking both unit and counit components to be negation gives a valid equivalence (each triangle
  composite is `(-) ≫ (-) = 𝟙`), but at the integer identity structure the base component is the
  nonidentity automorphism `z ↦ -z`. Therefore this condition is genuine extra over-base content,
  not a restatement of being an equivalence.

By contrast, the *other adjoint triangle* really is derivable by `Equivalence.unit_inverse_comp`;
removing a separately declared premise for it would not remove any mathematical content.

## Audit 6: documentation, construction placement, and unfolding discipline

The module documentation matches the code: it claims the two explicit categorical equivalences,
strict forward/inverse comparison over the base, and identity projection of unit/counit components.
It does not advertise inaccessible categorical generalizations, accessibility, presentability,
concreteness, completeness, or converses absent from the source.

The construction is in a generic `CategoryTheory/Inserter/Algebra.lean` home, not an
accessibility-specific file, and imports only the generic endofunctor-algebra and inserter-basic
modules. Its named functors, isomorphisms, and `Equivalence` records are the target constructions,
not conditional helpers standing in for them. There is no existence corollary whose proof would
need to stand in for named data.

The explicit `change` in each stored triangle proof is immediately explained by a comment about
both factors reducing to identities at the carrier. The remaining proofs use ordinary
extensionality and simplification of the exposed identity/composition formulas. There are no
fragile `eqToHom`, `erw`, `HEq`, or case-split repairs requiring hidden semantic justification.
The four strict base lemmas need no unfolding comment beyond their `rfl` statements: both sides
have definitionally identical object and map assignments.

## Audit 7: pinned-Mathlib overlap

Content searches in the repository's pinned Mathlib for combinations of `Inserter` with `Algebra`,
`Coalgebra`, `toInserter`, and `ofInserter` found the two existing TODO items in
`CategoryTheory/Inserter/Basic.lean`:

```text
Link Inserter F (𝟭 C) with Endofunctor.Algebra F.
Link Inserter (𝟭 C) F with Endofunctor.Coalgebra F.
```

No already-implemented inserter/(co)algebra equivalence was found by those searches. The nearby
`Endofunctor.Algebra` equivalences `equivOfNatIso` and adjunction-based
`algebraCoalgebraEquiv` concern different comparisons and do not provide the missing inserter
links. `Inserter.mkIso` constructs one isomorphism between two inserter objects from a base
isomorphism; it is not an equivalence of the two categories at issue. Reusing a more general
existing (co)algebra/inserter equivalence was therefore not available in this pinned source.

This is deliberately only a statement about the content search of the current pinned Mathlib. It
is not a claim about external pull requests, other Tau Ceti files, or absence everywhere.

## Final target checks

| Intended check | Source-level semantic verdict |
|---|---|
| Algebra objects and morphism squares agree | Pass; exactly the same structure and square |
| Coalgebra and inserter squares agree | Pass; `h.symm`/`comm.symm` are precisely required |
| Explicit forward and inverse functors | Pass; four public named functors with field formulas |
| Genuine unit and counit natural isomorphisms | Pass; named `NatIso`s, identity components, naturality |
| Actual `Equivalence` values contain named data | Pass; direct structure fields plus `rfl` bridge lemmas |
| All definitional object round trips | Pass; four full-object `rfl` equalities |
| Four strict forget/projection equalities | Pass; all four public `rfl` lemmas |
| Unit/counit project to identities, including inverse components | Pass; eight public field formulas |
| Second adjoint triangle | Pass via Mathlib `unit_inverse_comp`; no redundant premise required |
| Boolean identity objects and nonidentity negation morphism | Valid by direct use of the public API; not executed |
| No extra mathematical assumptions | Pass; Q3 necessity separately `declined` |
| Documentation and reusable placement | Pass; no misleading generality or helper substitution found |
| Pinned-Mathlib duplication check | TODOs found; no implemented overlapping equivalence found by the stated search |

No source change is recommended by this audit. Compilation, elaboration, and downstream execution
remain outside the scope of this independent semantic interpretation.
