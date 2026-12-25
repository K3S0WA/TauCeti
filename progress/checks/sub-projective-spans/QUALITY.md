# Quality pass — `pr/sub-projective-spans` (MC §3.2.1)

- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0`.
- **Exact head:** `8eb159db4aa3ea2392dbb8847a31727a6e5e51af`.
- **Files and added lines:** 1,026 across `Projective/Arrow.lean` (416), `Projective/Span.lean`
  (561), and `Projective/Square.lean` (49).
- **Description.** Constructs the projective model structures on arrows, spans and commutative
  squares. Cofibrations are characterized by actual relative-latching maps, weak equivalences and
  fibrations are levelwise, and the cofibrant-span characterization identifies the canonical
  latching maps.
- **Three checks on exact head:** changed-module warning-fatal build (**2,218 jobs**), exact-base
  lint (**189 declarations/13 environment linters/no findings**), and native LocalAxioms
  (**189 declarations/zero violations**). All exact-source warning-fatal replays and actual
  `long_lines.py` also pass. No full verifier or full receipt is required.

Quality pass:
- Q1 Mathlib duplicates: checked — upstream has no `Projective` target path or parallel
  `ArrowLatchingData`, `ModelCategory.arrow`, `ModelCategory.span` or `isCofibrant_span_iff`
  declarations. The proof reuses actual pushout/latching and functor-category APIs instead of
  duplicating their statements.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — upstream main has no target files or
  target declarations. Live open-PR searches for `ModelCategory.span` and `isCofibrant_span_iff`
  returned zero with `incomplete_results=false`; raw responses are archived.
- Q3 Hypotheses: needed to state — the model-category structure supplies the two weak factorization
  systems and levelwise classes, while pushouts and factorization data define the actual relative
  latching maps. The arrow/span/square shapes determine the diagram categories. No claim is made
  that every retained colimit or model-category premise is minimal.
- Q4 Section variables: checked — diagram shapes, universes and class parameters remain explicit;
  exact-base unused-section/argument lint passes.
- Q5 Proofs of at most 50 lines: checked — conservative spans are at most 46 lines; every file is
  below 1,250 lines and the branch adds 1,026 lines total.

Rules 1–24 checklist: no `sorry`, new axiom, `native_decide`, `set_option`, meta code, anonymous
`example`, Consumer/Checks/Examples file, duplicate new file or stacked dependency is included.
The relative-latching characterization is stated once per shape, and the cofibrant-object result is
derived from the actual initial-diagram data.
