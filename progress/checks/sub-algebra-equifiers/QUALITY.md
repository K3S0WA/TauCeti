# Quality pass — `pr/sub-algebra-equifiers` (AL §1.2.1–1.2.2, §5.1.1–5.1.2)

- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0`.
- **Exact head:** `a173959fef08bf8ad7721c025aa6a804dc3750f2`.
- **Files and added lines:** 1,508 across `Endofunctor/Pointed.lean` (154),
  `Inserter/Algebra.lean` (296), `Presentable/Equifier.lean` (181), and
  `Presentable/AlgebraEquifiers.lean` (877).
- **Description.** Defines pointed and copointed (co)algebra categories, generic and joint equifiers,
  and proves repleteness and the appropriate colimit/limit closure. It constructs strict-over-the-base
  equivalences between endofunctor (co)algebras and inserters, between pointed/copointed structures and
  single equifiers, and between monad/comonad (co)algebras and joint equifiers of exactly two pairs.
- **Three checks on exact head:** changed-module warning-fatal build (**1,810 jobs**), exact-base
  lint (**418 declarations/13 environment linters/no findings**), and native LocalAxioms
  (**418 declarations/zero violations**). All four exact-source warning-fatal replays, actual
  `long_lines.py`, and an ordinary-import six-equivalence consumer also pass. No full verifier or full
  receipt is required.

Quality pass:
- Q1 Mathlib duplicates: checked — pinned Mathlib has no pointed/copointed category, equifier or
  algebra-equifier declarations. The development uses Mathlib's raw endofunctor and (co)monad
  structures, inserters and `ObjectProperty.FullSubcategory` rather than duplicating them.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — upstream main has none of the four paths
  or distinctive declarations. The live `algebraEquifier` search returned zero with
  `incomplete_results=false`; #67569 was inspected and concerns isofibrations, explicitly leaving these
  pointed/copointed categories for later rather than implementing this candidate.
- Q3 Hypotheses: checked — `Category` and the functor/natural-transformation or monad/comonad data are
  needed to state the constructions. For the generic closure results, identity and swap on the squaring
  endofunctor of `Type` equify to subsingleton sets, which are not closed under binary coproducts;
  the opposite-category construction gives the dual limit failure without target preservation. For the
  two-pair monad equifier, constant `true` on `Bool` for the identity monad is associative but nonunital;
  the conjunction-writer monad with `a(x,m)=if m then x else ¬x` is unital but nonassociative at
  `(x,false,false)`. Opposite categories give the counit/coassociativity separations.
- Q4 Section variables: checked — no accessibility, smallness, preservation or other optional premise
  leaks into the six equivalences. Full signatures and exact-base unused-section/argument lint pass.
- Q5 Proofs of at most 50 lines: checked — the four conservative declaration reports have maxima 17,
  12, 21 and 20 lines. The two repeated equivalence/morphism patterns share the generic equifier and
  inserter APIs rather than introducing long duplicate proofs.

Rules 1–24 checklist: no `sorry`, new axiom, `native_decide`, `set_option`, meta code, anonymous
`example`, Consumer/Checks/Examples file, duplicate new file or stacked dependency is included.
The two category instances have explicit statement-based names; example-only and transitively redundant imports were removed, and the stale module
docstring was revised. Every equivalence exposes forward/inverse functors, unit/counit isomorphisms,
computation lemmas and strict forgetful-functor compatibility. All four files are below 1,250 lines and
the branch adds 1,508 lines total.
