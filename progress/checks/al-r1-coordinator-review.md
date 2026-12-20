# AL §7.1.3 r1 — new-pin coordinator record

## Result and preservation

New branch `pr/accessibility-completeness-r1` is at
`eb6bc58d03943e29d0094434b7c376233f4388e8` on main
`f8c5a446a64dd7e09b4688a151e74f0b7587e72b`. It contains exactly 173 additions in two files.
Both files are byte-identical to the previously reviewed local theorem/restricted-Yoneda
construction; their hashes are in `al-r1-sources.sha256`. The original
`pr/accessibility-completeness` remains unchanged at `2133084d0fb1198ece4d711aef24b274d54258bb`.

The public statement is unchanged:
`[IsAccessibleCategory.{w} C] → (HasLimitsOfSize.{w,w} C ↔ HasColimitsOfSize.{w,w} C)`.
The forward construction uses restricted Yoneda accessibility, density, the accessible solution-set
adjoint-functor theorem, an actual reflective construction, and `hasColimits_of_reflective`.
The reverse uses the existing locally-presentable completeness result. No forbidden direct-Kan or
diagonal solution-set shortcut was used.

## Actual verification at the matching pins

Both modules passed `--iofail` together: **2,650 jobs**. The exact source tree was then clean and
committed at the head above. To validate its receipt:

`python3 .skill/tauceti-contribute/scripts/tauceti.py --repo ../verify-accessible-completeness-4.38 verify --no-fetch`

returned 0 and `ALL LOCAL CHECKS PASS`. The receipt
`eb6bc58d0394-20261220T171106-n8xo0zm7`, archived as `al-r1-receipt.json`, has six passing stages:
precheck, cache 3s/9s, build 160s, test 45s, lint 388s. The 12 compiled declarations have zero
axiom violations; the module system has 77,657 declarations. The receipt itself has `ok: true`,
`complete: true`, `dirty: false`, base f8c5a446, Lean 4.38.0-rc1, Mathlib 59eeb892.
These are local scoped checks only, not external CI, review or merge.

## Quality pass

Quality pass:
- Q1 Mathlib duplicates: checked — the preserved restricted-Yoneda construction and exact public theorem use the new pinned categorical APIs directly; imports successfully resolve, and the public theorem is not a renaming/wrapper of an existing local completeness statement. The statements/proofs retain the small dense category of presentable objects rather than an inaccessible-cardinal-only weakening.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — both module paths are absent on current main; actual close-PR queries for `AccessibleLimits` and `hasLimitsOfSize_iff_hasColimitsOfSize` returned zero, with `incomplete_results=false`. Scope: AR §7.1.3 outside TauCetiRoadmap#7256.
- Q3 Hypotheses: checked — the existing roadmap/small-dense/regular-cardinal/presentability premises are retained. Completeness is used for the accessible solution-set adjoint-functor theorem, density to recover the ambient category from the presheaf model, regularity/accessibility for the small-presentability and accessibility steps, and colimits/completeness separately in the two exact directions. No n≥2, connectedness, compactness or collar premise is smuggled in. There is no newly added choice of bound or hidden model-category premise. Formation requirements were not weakened on the grounds of old 4.37 compilation. No new removal counterexample was invented for these established necessary theorem-forming premises.
- Q4 Section variables: checked — the independent universe parameters are retained; κ comes from actual accessibility only at the construction stage; `F.IsDense`, cardinal presentability, SmallCategory and regularity premises are confined to the reflector that consumes them. Ordinary consumers cover both directions and instantiation of the explicit reflector without importing implementation-only APIs.
- Q5 Proofs of at most 50 lines: checked — the 121-line main and 52-line consumer preserve the accepted short helper structure. The reflector definition and dense accessible helper remain specialized uses of general theorems, not repeated inline constructions; every declaration/proof is under 50 lines.

Typeclass review: named completeness/cocompleteness implications remain the explicit directional
results from the roadmap, rather than automatically synthesizing arbitrary copresheaf/limit instances.
The data-dependent reflector remains the accepted parameterized `instance_reducible` definition;
clients supply the dense functor, regular cardinal and presentability data. Ordinary-imports of all
four consumer declarations passed in the new-pin full build/receipt. None of the previous proposed
left-Kan/diagonal shortcuts was reintroduced.

## Publication state

A fresh exact branch-name search on the fork before and after the returned push error produced no
r1 branch entry. The push returned
`service_error: github_unavailable: the platform's git did not finish in time`.
Therefore this is NOT yet a listed/published submission. Once and only when exact public-head/file
confirmation exists, the corresponding entry must include:

`scope: AL §7.1.3 outside TauCetiRoadmap#7256`

No PR, issue or comment was opened or assumed.
