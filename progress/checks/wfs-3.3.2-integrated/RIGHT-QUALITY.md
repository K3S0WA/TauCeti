# ClovenRightAccessible quality pass

Head: `994ccd7a6b734fb66776bfa329c217dd59d7d3c0`.
Base: `987aa4c88476e11c0d453331c1898c14f27192a0`.
Only committed file: `TauCeti/CategoryTheory/MorphismProperty/ClovenRightAccessible.lean` (+206/-0).

- checked — Q1 Mathlib duplicates: exact-name and content searches in the pinned Mathlib found no
  `ClovR` development, no `ClovenRightAccessible`, and none of the new principal names. The proof
  calls the existing pointed-algebra accessibility, created-limit, isofibration and adjoint
  theorems rather than duplicating them.
- checked — Q2 Tau Ceti duplicates: `git grep` at the exact base and `git log --all` for the new
  path found no hit. GitHub's public open-PR search API returned `total_count: 0`,
  `incomplete_results: false` on 2026-12-27 at 06:17–06:18 UTC for `ClovenRightAccessible`,
  `clovR_package`, and `rightClassLiftStruct` in `TauCetiProject/TauCeti`.
- checked — Q3 hypotheses: the theorem-by-theorem dispositions are below. Ambient `[Category C]`,
  universes, and the data `L`, `R`, `F`, `f`, and `A` are part of the statements, not removable
  side conditions. No unused section premise occurs in the warning-fatal build or scoped lint.
- checked — Q4 section variables: the ordinary-import consumer checks the arbitrary-universe
  fixed-factorization signature and instantiates the package at `Type 0`. The exact-base scoped
  lint and both warning-fatal replays report no unused-section or unused-argument finding.
- checked — Q5 declaration spans: all 20 declarations were inspected by the actual span script;
  the maximum span is 19 lines, below 50. The file is 206 lines and the diff is +206/-0.

## Theorem-by-theorem Q3

Two concrete examples on `Type 0` are used below. **Example A** is the identity-right
factorization `f = f ≫ 𝟙`, with `L = R = ⊤`. This is not a WFS: if `R = ⊤`, the left class of a
WFS consists of isomorphisms, while `⊤` also contains the nonisomorphism `Bool → PUnit`. With
`hf := top_apply _`, the other membership premise holds, but a diagonal for the new square would
make that map an isomorphism. **Example B** uses the same factorization and `L = ⊤`, but takes
`R` to contain exactly identity morphisms. This is a valid factorization datum and not a WFS,
since `R` is not closed under isomorphism. The nonidentity involution `not : Bool → Bool` has the
cloven retraction `not`, yet is not in `R`.

The accessibility hypotheses are sufficient rather than claimed necessary conditions: an
algebra category or a forgetful adjoint can exist for reasons not detected by the chosen
supplier. Declining a separate counterexample for those two hypotheses does not assert the
converse.

- declined — `ClovR.isAccessibleCategory`: no counterexample without local presentability of `C`
  is claimed, because the conclusion can hold for special non-presentable bases; this premise
  supplies accessibility and limits/colimits of the arrow category. No counterexample without
  accessibility of `F.Z` is claimed either, since algebras over a nonaccessible functor can be
  accessible for another reason; it is precisely the general supplier's sufficient hypothesis.
- n/a — `ClovR.forgetCreatesLimits`: no WFS, accessibility, or local-presentability premise is
  present. It is the existing pointed-algebra creation instance through the wrapper functor.
- declined — `ClovR.hasLimitsOfSize`: local presentability of `C` is the chosen uniform source of
  small arrow limits. No necessity counterexample is claimed: special algebra categories can be
  complete even when the base is not locally presentable. The theorem does not assert the
  converse. Accessibility of `F.Z` is not assumed and is not needed.
- declined — `ClovR.isLocallyPresentable`: the two premises have the same dispositions as for
  `isAccessibleCategory`. Created limits plus accessible completeness supply the missing
  colimits; no claim is made that either premise is necessary in every special case.
- declined — `ClovR.forget_isRightAdjoint`: no counterexample without local presentability or
  accessible `F.Z` is claimed, because a right adjoint may exist for a special nonaccessible
  reason. These are exactly the sufficient hypotheses of the accessible right-adjoint theorem;
  the WFS is deliberately not assumed.
- n/a — `ClovR.forget_isIsofibration`: only the pointed-endofunctor structure is needed; neither
  accessibility nor a WFS is assumed.
- n/a — `ClovR.retractSecondFactor`: no side hypothesis is present. The retract equation is
  exactly the algebra unit law, so a WFS must not be added.
- n/a — `ClovR.rightRetracts_obj`: no WFS is assumed. The exhibited retract is sufficient for
  membership in `F.rightRetracts` by its public introduction lemma.
- checked — `ClovR.right_obj`: Example B gives a cloven object outside `R` without the WFS
  premise, while retaining valid factorization data. No local-presentability or accessibility
  premise is used.
- n/a — `ClovR.rightClassSelfSquare`: no WFS or right-membership premise is present. Only the
  factorization identity is used, so adding either premise would be redundant.
- checked — `ClovR.rightClassLiftStruct`: Example A satisfies `hf : R f.hom` but has no such lift
  without the WFS premise. This simultaneously rules out treating `hf` alone as sufficient.
- checked — `ClovR.rightClassRetraction`: Example A applies; without a WFS, `hf` does not supply
  the retraction appearing in the definition.
- checked — `ClovR.i_rightClassRetraction`: Example A shows why the WFS cannot be dropped from
  the well-formed lift whose left triangle is projected. `hf` is retained and satisfied in the
  example, so no hidden strengthening is present.
- checked — `ClovR.rightClassRetraction_hom`: the same Example A disposition applies to the
  right triangle; there is no additional premise beyond the WFS, `hf`, and the ambient data.
- checked — `ClovR.ofRightClass`: Example A is a direct counterexample to constructing this data
  from `hf` without a WFS. The construction is on the exact arrow, so no iso-closure premise is
  hidden.
- n/a — `ClovR.ofRightClass_obj`: the WFS and `hf` are required to form `ofRightClass`; the proof
  itself is the definitional object computation and introduces no further condition.
- n/a — `ClovR.ofRightClass_retractionMap`: likewise, the premises belong to the constructed
  object and the conclusion is its definitional retraction computation, not another existence
  assertion.
- checked — `ClovR.right_iff_exists_forget_obj_eq`: Example B makes the reverse implication false
  without a WFS: the cloven involution exists but is outside `R`. The forward implication is
  separately covered by Example A.
- checked — `ClovR.image_eq`: Example B makes strict-image membership differ from `R` without a
  WFS. No accessibility or local-presentability assumption is used in this exact-image theorem.
- n/a — `IsAccessibleWFS.clovR_package`: the explicit `h : IsAccessibleWFS L R` determines the
  chosen factorization occurring in the conclusion, so deleting it would change the statement,
  not merely remove a proof premise. Its three components are exposed by the existing API and
  installed separately; no extra cardinal or WFS hypothesis is introduced.

## Verification references

- Changed-module `--wfail` build: 3,092 jobs, pass.
- Exact-source and ordinary-consumer warning-fatal replays: pass.
- Exact-base scoped lint: 24 declarations, 4 documentation checks, 13 environment linters, pass.
- Native LocalAxioms: 24 compiled declarations, zero violations.
- Principal axioms: 20 reports, all subsets of `propext`, `Classical.choice`, `Quot.sound`.
- Actual long-line script: pass; declaration spans: maximum 19.
