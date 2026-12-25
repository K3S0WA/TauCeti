# Quality pass — `pr/sub-model-structure-uniqueness` (MC §1.1.4 and §2.3.2)

- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0`.
- **Exact head:** `2453ffee9c73992db80e764081e51ced12ca1e73`.
- **Files and added lines:** 562 across `ModelCategory/Localization.lean` (179) and
  `ModelCategory/ModelStructureUniqueness.lean` (383).
- **Description.** Proves that a morphism is a weak equivalence exactly when every localization at
  weak equivalences sends it to an isomorphism, without object-level bifibrancy assumptions. It then
  proves that two model structures with the same cofibrations and fibrant objects have the same weak
  equivalences and hence coincide, including recovery of the fibration and supporting data fields.
- **Three checks on exact head:** changed-module warning-fatal build (**1,904 jobs**), exact-base
  lint (**24 declarations/13 environment linters/no findings**), and native LocalAxioms
  (**27 declarations/zero violations**). Both exact-source warning-fatal replays, actual
  `long_lines.py`, and an ordinary-import consumer for all three principal results also pass. No full
  verifier or full receipt is required.

Quality pass:
- Q1 Mathlib duplicates: checked — the proof uses Mathlib's fundamental lemma, resolution squares,
  lifting and localization APIs. Neither pinned Mathlib nor upstream main has the arbitrary-localizer
  criterion or the two-structure uniqueness theorem; the other `weakEquivalences_eq` declarations are
  in unrelated K-injective and simplicial-set namespaces.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — upstream main has neither target path.
  Live exact open-PR searches for `weakEquivalence_iff_isIso_map` and `ModelStructureUniqueness`
  returned zero with `incomplete_results=false`; the sole broad-name hit #65607 was inspected and is
  elementary arithmetic, not model categories.
- Q3 Hypotheses: checked — `ModelCategory`, `Category` and the actual localization instance are
  needed to state the first result. A constant functor makes every mapped morphism an isomorphism and
  falsifies the converse in a model structure whose weak equivalences are only isomorphisms. For
  uniqueness, the degenerate model structures on `Type` formed by choosing all maps or isomorphisms
  for cofibrations, fibrations and weak equivalences give counterexamples when either cofibration or
  fibrant-object equality is omitted; the public conclusions have no bifibrancy premise.
- Q4 Section variables: checked — `M₁` and `M₂` are explicit and scoped with `letI` exactly where
  needed. Full signatures and exact-base unused-section/argument lint pass.
- Q5 Proofs of at most 50 lines: changed — the former 60-line localization proof is split into two
  private resolution-invertibility helpers and a short final theorem. Conservative declaration maxima
  are 42 and 50 lines; the public statements are unchanged.

Rules 1–24 checklist: no `sorry`, new axiom, `native_decide`, `set_option`, meta code, anonymous
`example`, Consumer/Checks/Examples file, duplicate new file or stacked dependency is included.
Existence-free named constructions and computation/characterization APIs are retained, no anonymous
hand-written instance occurs, and the only Tau Ceti import is the package's own Localization module.
Both files are below 1,250 lines and the branch adds 562 lines total.
