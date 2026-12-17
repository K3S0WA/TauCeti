# AL-5.1.1 — inserter equivalences

## Status and deliverables

The target is complete as a **candidate only**. Coordinator acceptance and canonical integration
were not performed. No canonical TauCeti source, pin, toolchain file, or roadmap file was edited;
no commit, push, PR, issue, or comment was made.

Proposed canonical module:

- [`TauCeti/CategoryTheory/Inserter/Algebra.lean`](TauCeti/CategoryTheory/Inserter/Algebra.lean),
  to be integrated at the same project-relative path.

Checks:

- [`Downstream.lean`](Downstream.lean): ordinary separate-module import and concrete witnesses.
- [`Signatures.lean`](Signatures.lean): principal signatures and `#print axioms`.
- [`verify.sh`](verify.sh): reproducible pinned verification; it deletes only its sandbox `.olean`
  before rebuilding, then tests the downstream import and source style.
- [`logs/verify-all.log`](logs/verify-all.log): exact consolidated command trace ending in
  `ALL CHECKS PASSED`.
- [`logs/signatures.log`](logs/signatures.log): principal signatures and allowed-axiom output.
- [`progress/HELP.md`](progress/HELP.md): recovered failed formulations and coordinator rule-18 note.

## Statement implemented

For every `{C : Type u} [Category.{v} C]` and every `T : C ⥤ C`, the file defines

```lean
Endofunctor.Algebra.inserterEquivalence (T : C ⥤ C) :
  Endofunctor.Algebra T ≌ Inserter T (𝟭 C)

Endofunctor.Coalgebra.inserterEquivalence (T : C ⥤ C) :
  Endofunctor.Coalgebra T ≌ Inserter (𝟭 C) T
```

These are actual `CategoryTheory.Equivalence` values. Each has separately named public forward and
inverse functors (`toInserter`, `ofInserter`) and separately named unit and counit natural
isomorphisms (`inserterUnitIso`, `inserterCounitIso`). Public field-computation lemmas identify the
four fields of each bundled equivalence. No object-type bijection or one-direction-only theorem is
used.

### Object and morphism API

For both orientations there are public simp lemmas computing:

- the carrier and structure map of every forward and inverse object;
- the underlying map of every forward and inverse morphism;
- both object-level round trips;
- the underlying carrier map of both directions of every unit and counit component.

The algebra morphism law is definitionally the inserter square. For coalgebras the inserter square
has the two sides reversed relative to `Endofunctor.Coalgebra.Hom.h`, so the implementation uses
exactly `f.h.symm` forward and `f.comm.symm` backward. This is the only orientation correction and
is visible in the two functor definitions.

### Precise meaning of “over the base”

The public API uses **strict equality of the composite functors**, not merely existence of an
unrelated equivalence or a natural isomorphism of triangles. The four lemmas are:

```lean
Algebra.toInserter_comp_proj :
  toInserter T ⋙ Inserter.proj T (𝟭 C) = Algebra.forget T

Algebra.ofInserter_comp_forget :
  ofInserter T ⋙ Algebra.forget T = Inserter.proj T (𝟭 C)

Coalgebra.toInserter_comp_proj :
  toInserter T ⋙ Inserter.proj (𝟭 C) T = Coalgebra.forget T

Coalgebra.ofInserter_comp_forget :
  ofInserter T ⋙ Coalgebra.forget T = Inserter.proj (𝟭 C) T
```

Moreover, the unit/counit computation lemmas say that every component projects to an identity in
the base: `.f` is the algebra/coalgebra forgetful map and `.hom` is the inserter projection map by
construction. Thus both functors and both natural isomorphisms are compatible with the base.

## Construction and proof design

`toInserter` and `ofInserter` preserve the carrier, structure map, and underlying morphism without
casts or `eqToHom`. The two object round trips are definitional, so every unit/counit component is
`Iso.refl _`. Naturalities use structure extensionality. Composition projections are first exposed
with `comp_f` or `Inserter.comp_hom`; the remaining simplification applies the public computation
lemmas and category identity laws.

The two triangle proofs each contain one specifically commented `change`, reducing their two
factors to identity morphisms on the carrier. There is no `erw`, `HEq`, cast patchwork, opaque
object equality, or undocumented unfolding. `@[expose]` appears on the explicit computational
constructions so exported `rfl` lemmas remain valid under the new module visibility rules.

The simp normal form is the original carrier/structure field or underlying base morphism. Simp
lemmas compute fields rather than unfolding whole equivalence proofs. No global instances, local
notation, unsafe/meta definitions, or compatibility aliases are introduced.

## Concrete consumption and non-vacuity

`Downstream.lean` has ordinary imports of
`TauCeti.CategoryTheory.Inserter.Algebra` and `Mathlib.CategoryTheory.Types.Basic`; it does not use
`import all` or same-file visibility tricks. It defines:

- the identity algebra and identity coalgebra on `Bool` for `𝟭 Type`;
- `boolNot : Bool ⟶ Bool`, using `TypeCat.ofHom fun b ↦ !b`, with `boolNot true = false`;
- Boolean negation as an endomorphism of both structures;
- successful forward maps and forward/inverse round-trip maps, all computing to `boolNot`;
- direct calls through `.functor` and `.inverse` of both bundled `inserterEquivalence` values;
- concrete unit and counit computations on both structures.

This consumes every main construction from a separate module and tests a genuine nonidentity base
morphism, not only identity morphisms.

## Verification

Final verification used Lean 4.37.0 and Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.
The actual checkout recorded by the final run was
`2696fc279927932e04f7f7eba32fd6df06a68df5`; it had advanced externally from the programme commit
during the run. The verifier records its checkout and pin on every run. All Lake artifacts it
writes are below this member directory.

The exact combined command is:

```bash
bash .ultramath/smxs1a9no/m2/verify.sh
```

from the project root. It runs the required contribution-script `lake env lean` wrapper for direct
compilation and module generation. For downstream imports it places only the sandbox build path in
front of the complete, unmodified `lake env`-provided `LEAN_PATH`.

Results:

- direct candidate compilation: exit 0, no diagnostics;
- fresh sandbox `.olean` build: exit 0, no diagnostics;
- separate downstream import and all concrete examples: exit 0, no diagnostics;
- principal-signature file: exit 0;
- every principal construction and strict triangle checked by `#print axioms` uses exactly the
  permitted set `{propext, Classical.choice, Quot.sound}`;
- source scan: no `sorry`, `admit`, new axiom, `native_decide`, `set_option`, unsafe/meta code,
  `erw`, `eqToHom`, `HEq`, `import all`, or execution command;
- all 297 candidate source lines are at most 100 columns; hashes are recorded in
  [`logs/final-sha256.txt`](logs/final-sha256.txt).

The PR-shaped scoped verifier was deliberately **not run**: programme rule 17 permits it only on a
committed TauCeti-only diff, and this is an unintegrated noncanonical candidate. A full canonical
project build was not claimed or run.

## Quality pass

Quality pass:
- Q1 Mathlib duplicates: checked — the pinned tree was searched by content and only the TODO in
  `Inserter/Basic.lean` was found. At live `master` commit
  `ec1deb382475afb45e011b2d4ce1bb1be0971186`, all 1,141 `Mathlib/CategoryTheory` Lean files were
  downloaded into this member's scratch area and searched; the only relevant source was still that
  TODO, and `Endofunctor/EquivInserter.lean` returned 404. See
  [`logs/duplicates/mathlib-current-content.txt`](logs/duplicates/mathlib-current-content.txt).
  Closed tracking PR #44766 does contain a 97-line unmerged `EquivInserter.lean`; its direct
  functors and identity unit/counit duplicate the mathematics, with names `equivInserter` and with
  natural-isomorphism rather than strict base triangles. Its exact patch is preserved in
  [`logs/duplicates/mathlib-pr-44766-files.json`](logs/duplicates/mathlib-pr-44766-files.json). It
  is absent from current `master` and from the pin, so it cannot be reused as an import. Open PRs
  #45982 and #45983 were checked by file list and patch and contain no algebra/coalgebra–inserter
  equivalence. PR searches are scoped to reported titles/bodies/files, not claimed to prove that no
  unreported branch exists. Sources: <https://github.com/leanprover-community/mathlib4/pull/44766>,
  <https://github.com/leanprover-community/mathlib4/pull/45982>, and
  <https://github.com/leanprover-community/mathlib4/pull/45983>.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — local `tauceti/main` is the live main
  commit `b31dc62b2a489c8c1f7904e3002eea3556927c88`; content search found no relevant declarations.
  The broad PR search found open #58753 and closed #58194, both difference-connection work. The
  added-file patch of #58753 was checked and has no target equivalence or generic inserter/algebra
  module. Exact-name title/body searches returned zero results; these searches and the current-main
  check are recorded under [`logs/duplicates`](logs/duplicates).
- Q3 Hypotheses: declined — there are no mathematical premises to test with counterexamples. The
  sole instance is the structural `[Category.{v} C]`, without which the source and target categories
  and their composition equations are not defined. There are no accessibility, smallness,
  cardinality, choice, limits, concrete-category, or faithfulness assumptions and no hidden
  hypotheses in helper declarations.
- Q4 Section variables: checked — the only section variables are implicit `C`, its explicit
  category instance, and explicit `T`; every one appears in every principal signature. Object and
  morphism variables are declared locally in their intended order. Universes `u` and `v` are
  independent and general. The public named functors, natural isomorphisms, and equivalence values
  precede all compatibility consequences; there is no existence-only substitute and no existential
  claim whose witness order could be hidden.
- Q5 Proofs of at most 50 lines: checked — the longest tactic block is five lines including its
  explanatory comment. The complete generic module is 297 lines. Definitions carry docstrings,
  source orientation and the strict-base convention are documented, and every needed change or
  unfolding is explained above and at its proof site. Generic declarations are in the canonical
  reusable `TauCeti/CategoryTheory/Inserter` location, not in WFS or accessibility-only code.
  Concrete downstream consumption is present, and no roadmap Check for §5.1.1 is deferred.

`llp_rlp` naming is irrelevant to this target. Direction-B APIs were shared on the swarm board;
there are no unsupplied equality or unfolding lemmas hidden in that coordination.
