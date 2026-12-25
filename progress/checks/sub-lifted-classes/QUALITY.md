# Quality pass — `pr/sub-lifted-classes` (WFS §4.1.1)

- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0`.
- **Exact head:** `abc604d4d91b83f64dd52e7fe72711bfee3f1585`.
- **Files and added lines:** 181 across `MorphismProperty/Lifted.lean` (94) and
  `MorphismProperty/RightLifted.lean` (87).
- **Description.** Defines left- and right-lifted morphism classes and proves the adjunction
  transposition identities `(L.inverseImage V).rlp.llp = L.inverseImage V` and
  `(R.inverseImage U).llp.rlp = R.inverseImage U`. It constructs weak factorization systems from
  these exact pairs whenever the corresponding factorization data exists.
- **Three checks on exact head:** changed-module warning-fatal build (**1,842 jobs**), exact-base
  lint (**14 declarations/13 environment linters/no findings**), and native LocalAxioms
  (**14 declarations/zero violations**). Both exact-source warning-fatal replays, actual
  `long_lines.py`, and an ordinary-import consumer for all principal results also pass. No full
  verifier or full receipt is required.

Quality pass:
- Q1 Mathlib duplicates: checked — the proofs reuse adjunction transposition, `llp_rlp_llp`,
  `rlp_llp_rlp` and the WFS class identities. No existing declaration supplies the lifted pair or the
  factorization-conditional lifted WFS construction.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — upstream main has neither target path or
  declaration. Live exact searches for `leftLifted_llp_rlp`, `rightLifted_llp_rlp` and
  `isWeakFactorizationSystem_leftLifted` returned zero with `incomplete_results=false`.
- Q3 Hypotheses: declined — taking `L = ∅` (or dually `R = ∅`) makes the relevant lifting closure
  the isomorphisms rather than `∅`, so the original WFS premise cannot simply be dropped. The exact
  `HasFactorization` premise supplies the factorization data required by the WFS structure; it is not
  implied by the adjunction. No independent small counterexample establishing necessity of every
  left/right-adjoint premise is claimed; the transposition API is used without a stronger premise.
- Q4 Section variables: checked — the two adjoints and their chosen right-adjoint instances remain
  local to the corresponding declarations. Exact-base unused-section/argument lint passes.
- Q5 Proofs of at most 50 lines: checked — conservative declaration maxima are 23 and 10 lines.
  Transposition, the two closure identities and the factorization-conditional constructions remain
  separate declarations.

Rules 1–24 checklist: no `sorry`, new axiom, `native_decide`, `set_option`, meta code, anonymous
`example`, Consumer/Checks/Examples file, duplicate new file or stacked dependency is included.
The generic `llp_rlp` naming is used, each characterization is stated once, and no anonymous
hand-written instance occurs. Both files are below 1,250 lines and the branch adds 181 lines.
