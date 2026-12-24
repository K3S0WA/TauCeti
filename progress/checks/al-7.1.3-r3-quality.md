# Quality pass — `pr/accessibility-completeness-r3` (AL §7.1.3)

- **Requested by:** second note of 2026-12-24 on `claude-notes`, commit
  `29ecd420af1d37a31a1d9377ac594bef362143f7`; this is the next pull-request branch.
- **Upstream base:** `f55e3bd6b47cc7c07822fbe7aeca57efcf54ec92` (newest main at preparation).
- **Exact head:** `eaf25b75ecc3c6544e7e478e260ad03250b669cc`.
- **Only file:** `TauCeti/CategoryTheory/Presentable/AccessibleLimits.lean`, 125 lines; SHA-256
  `b13371be42945712db710230b11e17b6c8a8897e597bd3a9e85c6e9e5e6aa7c2`.
- **Requested changes:** the reflector drops `κ`, regularity and value-presentability arguments;
  obtains their common instance internally using `ObjectProperty.le_isCardinalPresentable` on
  `(⊤ : ObjectProperty A).map F`; and uses
  `Functor.isRightAdjoint_iff_isAccessible_and_preservesLimits` instead of repeating the
  solution-set argument. The downstream reflector call no longer supplies a cardinal.
- **Scope:** AL §7.1.3 is inside TauCetiRoadmap#7256. The r2 phrase “outside #7256” is not repeated.
- **Checks:** named 2,652-job `--wfail` build PASS; exact-source warning-fatal replay PASS;
  ordinary-import consumer and six principal axiom reports PASS with only propext,
  Classical.choice and Quot.sound; native LocalAxioms **11 declarations/zero violations**;
  focused `isModule` PASS; actual `long_lines.py` PASS; exact-base lint **11 declarations/13
  environment linters/no findings**; conservative declaration spans at most **27**.
- **Full receipt:** **none**. The 75-GiB full-verifier threshold was not reached. Deleting only
  eligible accepted/backed-up build outputs recovered 693 MiB and left approximately 16 GiB free.
  Per the second note's explicit fallback, the branch was completed with named build, lint and
  axiom checks instead. No full verifier, external CI, push or PR is claimed.

Quality pass:
- Q1 Mathlib duplicates: checked — at pinned upstream `f55e3bd6b4` and its Mathlib pin, exact
  searches for all three public declarations returned no match; the target path is absent on
  upstream main. The implementation reuses the actual restricted-Shrink-Yoneda, common-cardinal,
  accessible right-adjoint and reflective-colimit APIs. See [duplicate-local-search.log](al-7.1.3-r3/duplicate-local-search.log).
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — upstream main has neither the target
  path nor the declarations. The live exact open-PR search for
  `hasLimitsOfSize_iff_hasColimitsOfSize` returned zero with `incomplete_results=false`. The broad
  `AccessibleLimits` search returned only #67569 and #67588, the already-known isofibration and
  strict-pullback PRs, not AL §7.1.3 implementations. Raw responses: [broad search](al-7.1.3-r3/open-pr-accessible-limits.json) and
  [exact-theorem search](al-7.1.3-r3/open-pr-completeness-theorem.json). Scope: AL §7.1.3 is inside TauCetiRoadmap#7256.
- Q3 Hypotheses: checked — accessibility in the three completeness theorems is separated by the
  ordered class of small ordinals, which has small colimits but no terminal object, and by its
  opposite, which has small limits but no initial object. The discrete category on two objects is
  accessible and has neither small limits nor small colimits, separating the completeness and
  cocompleteness premises. For value presentability in
  `isCardinalAccessible_restrictedShrinkYoneda`, choose `X : Type w` that is not `κ`-presentable;
  the restricted Yoneda functor is then `Hom(X, -)`. For `F.IsDense` in the reflector, take `A`
  empty and `C = Type w`; for its completeness premise, take `C = A` discrete on two objects.
  After weakening the reflector signature, rule 23 was applied again: `κ`, regularity and value
  presentability are no longer premises and are obtained internally at a common cardinal.
- Q3 Accessibility in the reflector: declined — by weak Vopěnka's principle, limit-closed full
  subcategories of locally presentable categories are reflective, so a ZFC counterexample is not
  expected; this is the single exception explicitly requested by the steering note.
- Q4 Section variables: checked — independent universes remain, and only the construction that
  needs them retains accessibility, completeness, density, smallness and presentability premises.
  The removed cardinal and value-presentability variables no longer leak into the public reflector
  signature; exact-base lint and the ordinary-import consumer both pass.
- Q5 Proofs of at most 50 lines: checked — the five public declarations have conservative spans
  23, 27, 10, 8 and 6 lines respectively. The actual long-line checker, 2,652-job named build,
  warning-fatal replay and exact-base lint all pass.

Rules 1–24 checklist: the branch adds no anonymous example, duplicate characterization,
class-field restatement, Checks/Consumer file, new axiom, `sorry`, `native_decide`, `set_option`,
meta code, unmerged helper or stacked dependency. Rule 22 does not require a rename: no implication
between dual classes is added. Rule 23 was applied explicitly after weakening the reflector. Rule
24 adds no redundant model-category/colimits instances and was not retroactively applied to MC
§3.2.7 or §3.3.2. The r2 branch remains immutable; r3 is a new independent branch.
