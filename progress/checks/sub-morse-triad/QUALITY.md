# Quality pass — `pr/sub-morse-triad` (GT1.3.1.02)

- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0`.
- **Exact head:** `06951e00d82b1d39231d1a8353c6e9400e7a7e3e`.
- **Files and added lines:** 690 across `Morse/Interior.lean` (120) and
  `Morse/Triad/Existence.lean` (570).
- **Description.** Identifies interior criticality, nondegeneracy and smoothness with their ambient
  counterparts, then constructs excellent Morse functions on every compact triad with exact endpoint
  fibres and pairwise-distinct critical values. The empty-boundary case is handled separately, and a
  corollary exposes finiteness of the critical set and an explicit interval witness.
- **Three checks on exact head:** changed-module warning-fatal build (**12,296 jobs**), exact-base
  lint (**45 declarations/13 environment linters/no findings**), and native LocalAxioms
  (**45 declarations/zero violations**). Both exact-source warning-fatal replays, actual
  `long_lines.py`, and an ordinary-import consumer for the general, finiteness and interval APIs also
  pass. No full verifier or full receipt is required.

Quality pass:
- Q1 Mathlib duplicates: checked — the work reuses boundary-defining functions, interior/model
  transport, relative Morse approximation and the landed critical-value separation theorem. Its new
  content is the initial interpolation, interior approximation and support-controlled extension, not a
  duplicate of those landed results.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — upstream main has neither target path nor
  the general existence declaration. Live exact open-PR searches for
  `exists_isTriadFunction_isExcellent` and `isMorse_comp_subtypeVal_interior_iff` returned zero with
  `incomplete_results=false`. No collar or full-boundary-gluing declaration is included.
- Q3 Hypotheses: declined — the closed endpoint sets are necessary because endpoint fibres of a
  continuous triad function are closed, and nonempty overlap would force `0 = 1`. The boundary-union
  equation is the triad condition itself. Compactness, Hausdorffness and the standard half-space
  structure are retained without adding boundaryless, second-countability or normal-space premises;
  exhaustive minimality of every typeclass hypothesis was not established and is not claimed.
- Q4 Section variables: checked — unnecessary hypotheses are explicitly omitted where possible, and
  exact-base unused-section/argument lint passes on both modules.
- Q5 Proofs of at most 50 lines: checked — conservative declaration maxima are 23 and 48 lines.
  Protected approximation, value bounds, global-Morse and extension steps are separate private helpers;
  the rejected 90-line shared-scope version is not included.

Rules 1–24 checklist: no `sorry`, new axiom, `native_decide`, `set_option`, meta code, anonymous
`example`, Consumer/Checks/Examples file, duplicate new file or stacked dependency is included.
The permanent TauCetiRoadmap#285 exclusion is respected, and all eleven Tau Ceti dependencies already
exist upstream. Both files are below 1,250 lines and the branch adds 690 lines total.
