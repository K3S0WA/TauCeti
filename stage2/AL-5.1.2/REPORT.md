# AL-5.1.2: algebra categories as equifiers

## Status

Complete candidate for AccessibleLimits README §5.1.2, including both exact `Suggested.lean`
structures/category instances and all four explicit categorical equivalences. There are no `sorry`s,
deferred target statements, extra accessibility hypotheses, or edits to canonical Tau Ceti files.
This is a draft for coordinator review, not an accepted integration.

Roadmap source: `TauCetiRoadmap/ModelCategoryTheory/AccessibleLimits/README.md`, §5.1.2, and the
Layer 5 `Algebra` section of `Suggested.lean`.

## Candidate files and canonical placement

* `TauCeti/CategoryTheory/Endofunctor/Pointed.lean`: the generic pointed/copointed structures,
  their category instances and forgetful functors, object/morphism computation APIs, identity
  structures, and concrete negation morphisms.
* `TauCeti/CategoryTheory/Presentable/AlgebraEquifiers.lean`: the natural transformations,
  equifier membership APIs, forward/inverse functors, unit/counit isomorphisms, four categorical
  equivalences, and strict over-the-base compatibility lemmas. This is separate from direction A's
  inserter-equivalence candidate and has no dependency on it.

The definitions use only `{C : Type u} [Category.{v} C]`. Principal signatures show both new
object structures in `Type (max u v)`, exactly as Mathlib's `Monad.Algebra` and
`Comonad.Coalgebra` universe pattern.

## Exact structures and public API

`PointedEndofunctor.Algebra R η` has precisely:

* `obj : C`;
* `str : R.obj obj ⟶ obj`;
* `unit : η.app obj ≫ str = 𝟙 obj`.

Its `Hom` has precisely `f` and `comm : R.map f ≫ B.str = A.str ≫ f`.
`CopointedEndofunctor.Coalgebra L ε` has precisely `obj`, `str : obj ⟶ L.obj obj`, and
`counit : str ≫ ε.app obj = 𝟙 obj`. Its `Hom.comm` is the exact dual equation
`A.str ≫ L.map f = f ≫ B.str`. No multiplication, associativity/coassociativity, monad/comonad
axiom, accessibility, smallness, or extra unitality premise was added.

The generated structure constructors/projections and `[ext]` lemmas provide introduction and
elimination. `forget`, `id_f`, `comp_f`, and `identity_obj`/`identity_str` expose computation.
In the equifier module, every forward/inverse functor has explicit object, structure-map, and
morphism projection lemmas. Unit/counit natural isomorphisms have named definitions, field lemmas,
and direct underlying-morphism component lemmas on the equivalence packages themselves.

## The four identifications

Writing `U` for the appropriate inserter projection and `a` for an inserter object's structure
map, the constructed equations are:

| Category | Equifier data | Named equivalence |
|---|---|---|
| `PointedEndofunctor.Algebra R η` | `η ≫ a = 𝟙`, with `U ⟶ U` | `PointedEndofunctor.Algebra.unitEquifierEquivalence` |
| `CopointedEndofunctor.Coalgebra L ε` | `a ≫ ε = 𝟙`, with `U ⟶ U` | `CopointedEndofunctor.Coalgebra.counitEquifierEquivalence` |
| `Monad.Algebra T` | `false`: `η ≫ a = 𝟙`; `true`: `μ ≫ a = T.map a ≫ a` | `Monad.algebraEquifierEquivalence` |
| `Comonad.Coalgebra T` | `false`: `a ≫ ε = 𝟙`; `true`: `a ≫ δ = a ≫ T.map a` | `Comonad.coalgebraEquifierEquivalence` |

For monads the associativity pair has source `U ⋙ T ⋙ T` and target `U`. For comonads the
coassociativity pair has source `U` and target `U ⋙ T ⋙ T`, matching the roadmap's source-functor
requirements. `unitEnd` and `counitEnd` construct the single-law transformations; the associativity
and coassociativity transformations are `algebraAssocLeft`/`Right` and
`coalgebraCoassocLeft`/`Right`. The dependent `Bool` families instantiate the existing arbitrary
index `jointEquifier`, not a new finite-only equifier. `mem_algebraEquifier_iff` and
`mem_coalgebraEquifier_iff` expose exactly the conjunction of the two laws.

Each equivalence has direct named `to...` and `of...` functors and `toOf...Iso`/`ofTo...Iso`
natural isomorphisms. Every round trip is definitionally identity on carriers, structures, and
morphisms; law proofs are irrelevant. The equivalences are **strictly over the base**: eight
`to..._comp_forget` and `of..._comp_forget` equalities identify both directions with the composite
of equifier inclusion and inserter projection. This is stronger than merely preserving objects up
to a bijection or proving only a membership iff.

## Verification and concrete consumption

Run from the project root:

```sh
bash .ultramath/smxs1a9no/m1/checks/rebuild.sh
```

The script uses `python3 .skill/tauceti-contribute/scripts/tauceti.py lake env ...`, rebuilds the
exact canonical `Equifier` source into the private output tree, builds both candidates, and checks
an ordinary consumer import and signatures/axioms. `checks/final-rebuild.log` is the complete clean
run with pinned Lean 4.37.0. Separate logs are `pointed-compile.log`,
`full-module-compile.log`, `downstream-import.log`, and `signatures-and-axioms.log`.
All four equivalences, all forward functors, and all four law-pair transformations report only the
allowed axioms `propext`, `Classical.choice`, and `Quot.sound`.

`checks/Downstream.lean` imports only
`TauCeti.CategoryTheory.Presentable.AlgebraEquifiers`. It constructs pointed/copointed identity
structures and identity-(co)monad algebras on `ℤ`, lifts the non-identity base morphism
`TypeCat.ofHom (fun n : ℤ ↦ -n)` in all four categories, computes all four equivalence units,
computes all four forward maps, and checks strict forgetful compatibility. This also tests pinned
Mathlib's wrapped `Type` morphisms without raw-function elaboration hacks.

The PR-shaped scoped verifier was **not run**: programme rule 17 restricts it to committed
TauCeti-only changes, while these are intentionally uncommitted private candidates. No canonical
pins/tooling were changed and no PR-shaped acceptance is claimed.

## Quality pass

- Q1 Mathlib duplicates: checked — searched the pinned Mathlib tree by content, including
  `Inserter/Basic`, `Endofunctor/Algebra`, and Monad/Comonad algebra modules. Closed, unmerged
  Mathlib PR #44766 (head `6b52c87...`) was inspected, not merely searched by declaration name.
  Its alternate full-subcategory pointed/copointed API and its staged one-pair monad/comonad
  equifiers do not provide the required standalone structures or two-pair joint equifiers. Its
  equations and orientations agree with this candidate; since it is unmerged, there is no pinned
  API to reuse. Raw current-master checks for its `Pointed/Algebra.lean` and `EquivInserter.lean`
  returned 404. Primary patch data are saved in `checks/mathlib-pr-44766-files.json`.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — `git grep` on local `tauceti/main`
  found no pointed/copointed namespaces or matching equifier definitions; the supplied `Equifier`
  API is reused rather than duplicated. Live GitHub open-PR searches for the new namespace terms,
  `equifier`, and `AccessibleLimits` each returned zero on 2026-12-17. Results and scope are saved
  in `checks/duplication-summary.json`.
- Q3 Hypotheses: checked — every logical membership/law premise is one of the two exact equations
  being introduced or extracted. On `Bool`, constant `true` for the identity monad satisfies
  associativity but not unit. For the writer monad `X ↦ X × Bool` under `(∧, true)`,
  `a(x,m) = if m then x else ¬x` satisfies unit but fails associativity at `(x,false,false)`;
  dualizing in `Typeᵒᵖ` handles the independent coalgebra premises. Dropping a membership proof
  entirely is refuted already by the nonidentity endomorphism `not` on `Bool`.
declined — `[Category C]` and the explicit functor/natural-transformation/(co)monad parameters
  have no counterexample analysis because they are ambient mathematical data needed to state the
  roadmap target, not optional propositional hypotheses. No accessibility, finiteness, smallness,
  presentability, or additional typeclass premise appears in any principal signature.
- Q4 Section variables: checked — `#check @...` output in `signatures-and-axioms.log` exposes all
  section binders. No declaration acquired an unused section instance or binder; the `Bool` law
  index is fixed per family, not a hidden parameter of the resulting categories.
- Q5 Proofs of at most 50 lines: checked — every proof and definition body is below 50 lines;
  independent naturality and membership steps are named public constructions rather than repeated
  monolithic equivalence proofs. No global instance declaration failed.

## Statement, placement, and proof-design review

The code was compared field-by-field with `Suggested.lean` and equation-by-equation with Mathlib's
`Monad.Algebra.unit`/`assoc` and `Comonad.Coalgebra.counit`/`coassoc`. The inserter equation is
reversed on the coalgebra side; both forward coalgebra maps deliberately use `Hom.comm.symm`/`h.symm`
and inverse maps reverse back, rather than assuming the orientations coincide.

All equifier membership unfolding goes through `mem_equifier`/`mem_jointEquifier` or the new public
iff APIs. The only explicit simplification of `NatIso.ofComponents` is in commented identity
triangle proofs and their public computation lemmas. Simp attributes are restricted to computation
projections and membership characterizations, not arbitrary proof search. There is no `change`,
`erw`, `eqToHom`, `HEq`, cast repair, unsafe/meta code, custom axiom, `native_decide`, or library
`set_option`; no mathematical formulation was abandoned.

Generic declarations are separated from the equifier-specific module and reuse
`ObjectProperty.FullSubcategory`, `ObjectProperty.homMk`, Mathlib inserters, and Tau Ceti's existing
arbitrary-index membership API. Library sources have copyright/module/public-import headers,
comments/docstrings for public constructions, and maximum line length 100 (the pointed file's
maximum is 97). Later §5.1.3 faithfulness/isofibration/limit claims are neither included nor
advertised.
