# `pr/sub-accessible-wfs-r1` — coordinator acceptance

Exact head `7c662bc31f19fe48c3ee41933ab1776edcc3d9cc`, over upstream
`c7483bbfab1e53caab482e0efec3939a7ed90ee5`; original `pr/sub-accessible-wfs` remains
`dcef8612eeea2e1c63a236d8404021313c5caee9`.

The four custom colimit-interchange declarations are gone. The cocone theorem uses
`ObjectProperty.preservesColimitsOfShape.prop_of_isColimit`, with `colimit.isColimit F` for the
chosen colimit, and no `HasCardinalFilteredColimits E κ` hypothesis. Coproduct instances are local,
the shrink-coyoneda API and generated reassociation forms are used, one-step scaffolding is private,
generic declarations have canonical homes, and the identity WFS uses
`IsWeakFactorizationSystem.mk'`.

`IsAccessibleWFS.of` has a characterizing iff; unused factorization/existential wrappers are gone.
`llpRlpFactorizationData` has executable `Z`, `i_app` and `p_app` equations. Naming is
predicate-first, naturality has only its four necessary hypotheses, and Rosický/GKR/HTT references
are included. Q3 explicitly handles E-colimits, shape-K colimits and accessibility of C.

Independent exact-head checks:

- Eight-file `+811/-1` scope, hashes, immutable-original check and forbidden/removed scans.
- Eight-module `--wfail` build: **2,926 jobs, pass**.
- All eight warning-fatal source replays and both ordinary consumers: pass.
- Nine principal axiom reports: exactly `propext`, `Classical.choice`, `Quot.sound`.
- Native LocalAxioms: **207 declarations, zero violations**.
- Exact-base scoped lint: **206 declarations, 13 environment linters, no findings**.
- Actual `long_lines.py`; member's 60 conservative declaration spans have maximum 29.

No full verifier, external CI, push, PR, issue or comment is claimed. Claude will push the branch
to TauCeti#71090.
