# Quality pass — `pr/sub-homotopy-colimits` (MC §3.1.1 and derived colimits)

- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0` (newest main at preparation).
- **Exact head:** `60f84620bdfbbaa174d26cf09c13c0f827868dea`.
- **Files and added lines:** 653 across
  `TauCeti/CategoryTheory/Localization/HomotopyColimits.lean` (530) and
  `TauCeti/CategoryTheory/Localization/HomotopyDerivedColimits.lean` (123).
- **Description.** Defines homotopy-colimit and homotopy-limit cocones through localization, with
  canonical comparison isomorphisms, transport, extension and precomposition invariance. It then
  identifies a cocone as a homotopy colimit exactly when the derived-colimit comparison is an
  isomorphism, providing the actual comparison API used by later model-category arguments.
- **Three checks on exact head:** changed-module warning-fatal build (**1,486 jobs**), exact-base
  lint (**74 declarations/13 environment linters/no findings**), and native LocalAxioms
  (**75 declarations/zero violations**). All exact-source warning-fatal replays and actual
  `long_lines.py` also pass. No full verifier or full receipt is required by the current rule.

Quality pass:
- Q1 Mathlib duplicates: checked — the upstream target paths are absent and exact-name searches in
  the pinned localization/model-category sources found no parallel `IsHomotopyColimitCocone`,
  `comparisonIso`, or derived-colimit comparison characterization. The implementation uses the
  actual localization and derived-adjunction APIs rather than renaming them.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — upstream main has neither file nor the
  target declarations. Live open-PR searches for `IsHomotopyColimitCocone` and
  `isHomotopyColimitCocone_iff_isIso_derivedColimitComparison` both returned zero with
  `incomplete_results=false`; raw responses are archived.
- Q3 Hypotheses: needed to state — the morphism property `W` and localization functors `L` and `LJ`
  define the localized homotopy comparison, and the small diagram category `J` defines the cocones.
  The objectwise weak-equivalence premise for precomposition and the cocone identity `hq` are the
  exact compatibility statements being proved, not additional model-category assumptions. No
  minimality or necessity claim is made for the localization framework itself.
- Q4 Section variables: checked — object and diagram universes are independent, and the source and
  target localization categories remain explicit. Exact-base unused-section/argument lint passes.
- Q5 Proofs of at most 50 lines: checked — conservative declaration spans are at most 30 lines;
  the derived comparison declarations span at most 17. Every file is below 1,250 lines and the
  branch adds 653 lines in total.

Rules 1–24 checklist: no `sorry`, new axiom, `native_decide`, `set_option`, meta code, anonymous
`example`, Consumer/Checks/Examples file, new helper outside `TauCeti/`, duplicate new file or
stacked dependency is included. The new `isIso_map_precompose` lemma is the single used form of
the invariance statement; the old declarations remain independent.
