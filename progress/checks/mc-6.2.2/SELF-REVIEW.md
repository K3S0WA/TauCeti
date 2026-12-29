# Iterative official-rubric self-review — MC §6.2.2

Final candidate: `42bc9abaeb9a58d7a92ad2c1a71b0890caed0832`.
Base: `1d7cd117db2f7731a20c5413e55cf60f9ee78f0a`.

## Review rounds actually run

- **Wiring check:** `review-initial.log`, base against base. Its empty `## Files` section was used
  only to verify the script/environment, never as candidate evidence.
- **Round 1:** `2bd77c246a6fae354e3eb1b463ca9995d07c47f6`, `review-round1.log`.
  The inventory had the expected six files. Exact-base lint found two missing local-instance
  docstrings; both were repaired. The complete source/consumer build and public statement review
  then found the local model-structure aliases in exported types.
- **Round 2:** `07248359e28a0bf337cdcd07d206f063e97680fb`, `review-round2.log`.
  The lint repair was verified. The API review removed the two aliases from every public signature
  and used explicit canonical model structures instead. Rebuild, consumer, exact-base lint, and
  native axioms were rerun.
- **Round 3:** `52a698495fd81093f863fa15447686d5225828ed`, `review-round3.log`.
  The explicit-signature log confirmed direct use of the canonical accessible structures. The
  attribution pass found missing Cisinski/HTT references in the two new dual modules and added
  them. The final 39-declaration Q1–Q5 table was regenerated.
- **Round 4 / final:** `42bc9abaeb9a58d7a92ad2c1a71b0890caed0832`, `review-round4.log`.
  The inventory again has exactly the same six files. No declaration changed in this
  documentation-only amendment. Final lint, native/public axioms, consumer, line, module-system,
  and clean-diff checks were rerun. No unresolved defect remains from the final full pass.

Each criterion below was applied to the full changed-file set and all sibling declarations, not
only the newest hunks. Script output was treated as a list of leads, not as a verdict; manual
findings and dispositions are recorded in `REVIEW-DISPOSITIONS.md`.

## Correctness

- **Inspected:** the exact target, both adjunction orientations, `derivedη_fac_app` and
  `derivedε_fac_app`, the left/right comparison maps, replacement objects, levelwise class
  equations, and every public signature. `AccessibleExplicit.lean` was run with
  `pp.explicit=true` to detect hidden instance leakage.
- **Found/changed:** two local aliases initially appeared in public types; they were replaced by
  `accessibleProjectiveModelCategory` and `accessibleInjectiveModelCategory` directly. The final
  signatures have the intended projective/injective structures and original base localization.
- **Remaining:** none. The right comparison is `L c.pt ⟶ Rlim (LJ F)`, and the right replacement
  comparison is `Rlim F ⟶ L (lim F'')`, as required. The left comparison has the dual orientation.

## Reuse

- **Inspected:** `reuse-initial.log`, `reuse-round2.log`, and `reuse-open-prs.log`, covering every
  declaration and every nontrivial proof-step family in full Mathlib/Tau Ceti text, including
  private declarations and opposite forms.
- **Found/changed:** reused `colimConstAdj`, `constLimAdj`, `derived`, `totalRightDerived`,
  `derivedColimit`, both standard resolutions, `Localization.isoOfHom`, the derived comparison
  criteria, and model factorization. No direct replacement was found for the new right development
  or either comparison isomorphism. The broader #70397 hit is the existing development already
  reused; focused open-PR searches returned zero matches.
- **Remaining:** no known duplicate. The two deleted aliases remain only in the historical search
  log and are explicitly excluded from the final 39-declaration scope.

## Scope

- **Inspected:** all six changed paths and every declaration.
- **Found/changed:** only §6.2.2 material and its immediate shared interfaces remain. No §6.2.3,
  inserter dependency, Consumer/Checks library file, dependency pin, script, lakefile, or `.github`
  change was introduced.
- **Remaining:** none. External counterexample and consumers are scratch artifacts only.

## Attribution

- **Inspected:** both new module docstrings and the changed accessible/derived module docstrings.
- **Found/changed:** added Cisinski 2.3.14, Definition 2.3.20, Example 2.3.21, and HTT after
  A.2.8.7/Remark A.2.8.8. The dual formal sources and Mathlib replacement sources are also named.
- **Remaining:** none.

## Public interface

- **Inspected:** every exported name/signature, local instance, characteristic equation, Hom
  bijection helper, resolution isomorphism and hom formula.
- **Found/changed:** added the four required characteristic/Hom helpers rather than exposing
  bodies. Removed model-structure aliases from public types. Kept named derived functors,
  adjunctions, replacement comparisons, and explicit levelwise propositions; no existential wrapper
  or replacement naturality premise was added.
- **Remaining:** the five local derived-functor/Quillen instances are implementation helpers only;
  scoped lint reports no missing required documentation or malformed public declaration.

## Generality

- **Inspected:** universe binders, arbitrary small `J`, arbitrary localizations, arbitrary diagram
  model structures with levelwise weak equivalences, and accessible specializations.
- **Found/changed:** generic results are proved before the accessible instances. No combinatorial or
  cofibrantly generated restriction was added. `Type w`, finite one-object and empty indices were
  instantiated externally.
- **Remaining:** Q3 is deliberately `declined` where no checked counterexample supports removing a
  premise; no unproved minimality assertion is made.

## Placement and imports

- **Inspected:** the dependency graph and every actual direct importer after the last import edit.
- **Found/changed:** `HomotopyDerivedLimits` sits beside `HomotopyDerivedColimits`; `DerivedLimits`
  sits beside `DerivedColimits`. The shared levelwise localization transport moved to
  `DerivedAdjunction`, avoiding a false right-to-left module dependency. No `AccessibleDiagram*`
  sibling was created. The direct-importer build passed.
- **Remaining:** no unused-import finding from the focused review or scoped lint.

## Naming

- **Inspected:** all 39 declaration names against their left-hand sides and the existing dual names.
- **Found/changed:** retained the established `derivedColimit*` pattern for `derivedLimit*`, used
  `_eq` only for equalities and `_iff` only for equivalences, and preserved `pResolutionObj` /
  `iResolutionObj` terminology. No compatibility alias was added.
- **Remaining:** none identified in the final pass.

## Documentation

- **Inspected:** module docstrings, all public declaration docstrings, hypotheses and orientations.
- **Found/changed:** repaired two missing local-instance docstrings and added the required
  mathematical references. Comparison and replacement formulas in the prose match the statements.
- **Remaining:** no scoped-lint documentation finding.

## Proofs

- **Inspected:** every proof longer than five lines and all review-script leads for silent unfolding,
  repetition, exposure, and long steps.
- **Found/changed:** used existing derived/comparison theorems rather than re-proving them. No
  `eqToHom`, `HEq`, opposite case-split repair, `sorry`, `native_decide`, new axiom, or exposed-body
  workaround was introduced. Character lines are at most 100 and declaration spans at most 35.
- **Remaining:** the repeated absolute-composition installations are required local instances, not
  duplicated standalone lemmas. The final script has no long-proof or silent-unfolding lead.

## Quality pass

- **Inspected:** all 39 declaration-specific Q1–Q5 rows, including local instances and hypotheses.
- **Found/changed:** refreshed searches, open-PR checks, signature review, and spans after the API
  repair. Q3 is explicitly `declined` wherever a counterexample was not compiled.
- **Remaining:** no unreported check. Full-library build/verifier was intentionally not run, per the
  task boundary; focused evidence is listed in `REPORT.md`.
