# Fifth-note review-fix launch specification

Upstream base: `c7483bbfab1e53caab482e0efec3939a7ed90ee5`, already merged into each head.
Read AGENTS.md, progress/RULES.md and the full findings at
`.scratch/review-fixes-fifth-20261226/71118-FINDINGS.md` and `71090-FINDINGS.md`.
Original branches and integrated proof refs are immutable. No MC §4.2.3 restart, push, PR,
issue, comment, other ref change, sorry, new axiom, native_decide, set_option or system Lean.
Use `repo/.skill/tauceti-contribute/scripts/tauceti.py --repo ABSOLUTE_WORKTREE` and absolute
consumer paths. Disk: at least 15 GiB before builds/replays, never below 10. Only TauCeti files,
new files under 1250 lines, lines at most 100, declaration spans at most 50. No library
Consumer/Checks/Examples file or anonymous example. Every branch needs exact-head changed-module
--wfail build, every changed-source warning-fatal replay, exact-base lint, native LocalAxioms and
external ordinary-import consumers. Redo Q1-Q5 including every identified Q3 gap. Commit and
report exact head/files/checks/gaps. Coordinator independently verifies and records. Collars and
gluing stay off limits.

## m1 — TauCeti#71118

Worktree `verify-accessible-completeness-r2`, NEW `pr/sub-inserter-accessible-r1`, merge head
`62b2a9e4bb40ff144dbb88db81f6865339e228fb`; original `bb61ae844d` immutable.

Apply all findings: move `Accessible.lean` to `Accessible/Basic.lean` and
`AccessibleLimits.lean` to `Accessible/Limits.lean`, updating every repository import. Move the
three smallness instances to new `Inserter/Small.lean`. Credit Joël Riou's
`Mathlib/CategoryTheory/Presentable/Comma.lean` in both. Delete `exists_underlying_lift` and use
empty-family `exists_family_maps`. Use `IsCardinalFiltered.coeq`, `uniformization_pair` and
`SharplyLT.exists_of_pair`. Make `isAccessibleCategory_inserter` and `isAccessible_proj`
instances. Rename projection predicates to `isCardinalAccessible_proj`,
`preservesCardinalPresentable_proj` and `isAccessible_proj`. Rename presentableUnderlying APIs
to actual `inverseImage_proj` terms. Add `presentableProjection_obj_left_obj`; generalize
`exists_common_stage` beyond Inserter if feasible. Remove unused `Presentable.Type` import.
Fix Nonempty Λ and extra `LocallySmall L` documentation. Redo Q3 for Nonempty ι, accessibility
of K/L and local smallness in density.

## m2 — TauCeti#71090

Worktree `verify-accessibility-completeness-r3`, NEW `pr/sub-accessible-wfs-r1`, merge head
`3c03a53e04928b40907ae2bfc3743b161a603826`; original `dcef8612ee` immutable.

Main reuse: import `Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits` and
prove `isCardinalAccessible_of_isColimit` by `prop_of_isColimit`, then derive the colimit form
with `colimit.isColimit F`. Delete the four interchange declarations and the
`HasCardinalFilteredColimits E κ` hypotheses. Apply every other finding: remove duplicate
coproduct instances and use `hasCoproductsOfShape_of_small` only locally; use
`shrinkCoyonedaObjObjEquiv` and its map lemma; generate reassoc forms instead of handwritten
_assoc; factor repeated Arrow projection accessibility locally; make proof scaffolding private;
move generic declarations to canonical Arrow/Presentable/Limits/WFS files; use
`IsWeakFactorizationSystem.mk'`; keep one `IsAccessibleWFS.of` and add `isAccessibleWFS_iff`;
remove unused `factorizationData` and existential wrappers; characterize
`llpRlpFactorizationData` Z/i/p and move the definition to `SmallObject/LocallyPresentable.lean`;
use predicate-first exact definition names; weaken and simp-annotate `ρFunctorObj_naturality`;
add accurate Rosický/GKR/HTT references. Redo Q3 for E-colimits, shape K and accessible C.
