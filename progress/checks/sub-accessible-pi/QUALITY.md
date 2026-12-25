# Quality pass — `pr/sub-accessible-pi` (AL §1.1.3)

- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0`.
- **Exact head:** `5fb5eefa7cb8c93bdfccd2e3c4bc6571b9cba3ed`.
- **Files and added lines:** 566 in `Presentable/Pi.lean`.
- **Description.** Proves componentwise presentability and accessibility in small products of
  categories, with binary-product specializations and accessible-functor APIs. It includes the
  explicit countably infinite counterexample showing that componentwise finite presentability does
  not imply finite presentability of the whole family. `OrdinalChains.lean` is excluded because it
  contains only wrappers of existing results.
- **Three checks on exact head:** changed-module warning-fatal build (**2,586 jobs**), exact-base
  lint (**58 declarations/13 environment linters/no findings**), and native LocalAxioms
  (**58 declarations/zero violations**). The exact-source warning-fatal replay, actual `long_lines.py`,
  and an ordinary-import consumer for all principal results also pass. No full verifier or full
  receipt is required.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib's `Limits/Pi.lean` requires the family index `I` and
  diagram shape `J` in the same universe. The retained component-cocone and componentwise-colimit
  API is used only in its genuinely more general independent-universe form, which is required by the
  later presentability proofs; direct substitution was checked and fails those universe constraints.
  No other declaration duplicates a pinned result.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — upstream main has neither target file or
  target declaration. Live exact searches for `isCardinalAccessibleCategory_pi`,
  `isCardinalPresentable_pi_iff` and `components_presentable_but_product_not` all returned zero with
  `incomplete_results=false`.
- Q3 Hypotheses: declined — the retained `HasCardinalLT I κ` premise has the explicit
  `components_presentable_but_product_not` counterexample at `ℵ₀`, and `Cardinal.aleph0 ≤ κ` is what
  makes `Bool` a valid small index in the binary argument. Exhaustive minimality of every component
  accessibility and functor-preservation premise is not established and is not claimed. The counterexample
  itself is retained as a named theorem, not an anonymous test.
- Q4 Section variables: checked — universes remain independent where required, binary-product
  parameters are explicit, and exact-base unused-section/argument lint passes.
- Q5 Proofs of at most 50 lines: checked — the 42 conservative declaration reports have maximum 45
  lines. Componentwise presentability, filtered-generator construction, binary-product transport and
  the finite-support counterexample remain separate declarations.

Rules 1–24 checklist: no `sorry`, new axiom, `native_decide`, `set_option`, meta code, anonymous
`example`, Consumer/Checks/Examples file, duplicate new file or stacked dependency is included.
`OrdinalChains.lean` was dropped rather than publishing wrappers, and its anonymous specialization and
unused import are gone. The file is below 1,250 lines and the branch adds 566 lines.
