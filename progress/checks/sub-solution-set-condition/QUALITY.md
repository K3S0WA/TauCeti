# Quality pass — `pr/sub-solution-set-condition` (MC §4.2.1)

- **Exact head:** `9c4727e01437e3455d8c618ae22d371cbaff76cb`.
- **Upstream base:** `6b499472c3d0a85cfd01265ba898e62e04b82f77`.
- **Files / added lines:** 96 in `TauCeti/AlgebraicTopology/ModelCategory/SolutionSetCondition.lean`.
- **Description.** Exposes Beke's solution-set condition for a class of morphisms, with antitonicity,
  the small-class solution, and the accessible/accessible-embedding solution. The exposed definition
  and the two restating lemmas/example from the older draft are handled according to the 2026-12-26
  note; no anonymous example remains.
- **Three checks on exact head:** changed-module warning-fatal build **2,618 jobs**; exact-base
  scoped lint **4 declarations/13 environment linters/no findings**; native LocalAxioms **5
  declarations/zero violations**. The exact-source warning-fatal replay, forbidden-construct scan,
  and declaration spans (maximum 24) also pass. No full verifier or full receipt is required and no
  external CI is claimed. The initial count assertions in my driver were corrected to these observed
  counts; no source or ref was changed.

Quality pass:
- Q1 Mathlib duplicates: checked — the proof uses Mathlib's functor-level
  `CategoryTheory.SolutionSetCondition` and `SolutionSetCondition.of_isCardinalAccessible`, rather
  than duplicating them. No declaration of the new class-level `SolutionSetConditionAt` occurs in
  upstream main.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — upstream main has no matching
  declaration. The issue search for `"SolutionSetConditionAt"` returned zero open PRs with
  `incomplete_results=false`; GitHub code search was unavailable anonymously (401), so that endpoint
  was not relied upon.
- Q3 Hypotheses: declined — smallness has the explicit proper-class counterexample: functions from
  a terminal object to every set. No small family covers every square from the terminal identity to
  all these maps, so dropping `[W.IsSmall]` invalidates the small-class theorem. The two accessibility
  instances are consumed directly by `SolutionSetCondition.of_isCardinalAccessible`; precise
  independent necessity/counterexamples for each accessibility instance are not established and are
  not claimed.
- Q4 Section variables: checked — exact-base unused-section/argument lint and warning-fatal replay
  pass, with no hidden instance binders.
- Q5 Proofs of at most 50 lines: checked — the four conservative declaration spans have maximum 24.
  The small-class, antitonicity and accessible-class arguments remain separate declarations.

Rules 1–37 checklist: no `sorry`, new axiom, `native_decide`, `set_option`, meta code, anonymous
`example`, Consumer/Checks/Examples file, duplicate new file, or stacked dependency is included.
The file is below 1,250 lines and the branch adds 96 lines.
