WAITING, not to be opened yet (remove this paragraph before opening). The local branch holds four commits: (1) `feat: the reduced mapping cone as a pushout`, which is the branch `claude/reduced-mapping-cone-pushout`; (2) `refactor: the base of a cellular pushout is a subcomplex` (`Pushout.lean`, `AdjunctionModel.lean`); (3) `refactor: the relative cylinder of a based CW complex` (`ReducedSuspension.lean`); (4) the CW structure. Commits 2 and 3 do not depend on 1 or on each other, and are to be pull requests of their own. The text below is for commit 4, once 1–3 are on main.

Title: feat: the CW structure on the reduced mapping cone of a cellular map

Roadmap: GeneralizedCohomology

This PR constructs a CW structure on the reduced mapping cone `C_f` of a cellular based map `f : X → Y`, where the basepoint of `X` is a 0-cell. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.3 Cofibers and open covers (G1.3)": "the Puppe sequence X → Y → C_f → ΣX → ΣY → ⋯ gives a long exact sequence of every reduced theory". The reduced theories of 1.1 are defined on pointed CW complexes, so they can be evaluated on `C_f` only once it is one. The open PR #75772 proves exactness of the Puppe sequence for based homotopy classes and does not treat cell structures.

- `TauCeti.BasedTopologicalSpace.reducedMappingCone.cwComplex`: the CW structure. `cellEquivZero` and `cellEquiv`: the cells are those of `Y` and, one dimension up, those of `X` other than the basepoint. The characteristic maps, open cells and closed cells are computed.
- `subcomplex`, `mapsTo_incl_skeletonLT`, `basepoint_mem_skeletonLT_one`, `finite_cwComplex`: `Y` is a subcomplex, its inclusion is cellular, the basepoint of `C_f` is a 0-cell, and `C_f` is finite when `X` and `Y` are. So the construction applies again to the inclusion `Y → C_f`.

The structure is that of a pushout along a cellular map (`CategoryTheory.IsPushout.cwComplexOfMapsToSkeletonLT`), applied to the square `isPushout_attachingMap` and to the CW structure `TauCeti.ReducedSuspension.cylinderRelCWComplex` on `X × I` relative to `X × {0, 1} ∪ {x₀} × I`.

Not here: the value of a reduced theory on `C_f`, and the comparison with the sequence of a CW pair.

Quality pass:
- Q1 Mathlib duplicates: checked — no change. Mathlib has no reduced mapping cone and no pushouts of its classical CW complexes.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — no change. The relative cylinder, the pushout square and the subcomplex of a pushout are those of main. I looked for `reducedMappingCone`, `RelCWComplex`, `IsPushout` and `Subcomplex` on main, and for "ReducedMappingCone", "mapping cone", "CW structure", "Puppe", "cofiber CW complex", "attaching map reduced mapping cone" and "subcomplex pushout cellular" in open PRs, and found no CW structure on a mapping cone.
- Q3 Hypotheses: declined — `reducedMappingCone.t2Space` assumes that `X` is a CW complex based at a 0-cell, because the proof uses the pushout of CW complexes; I expect it to hold for all Hausdorff `X` and `Y`. Dropped: that the basepoint of `Y` is a 0-cell, which follows from cellularity of `f`. That `X` and `Y` are Hausdorff CW complexes, that the basepoint of `X` is a 0-cell and that `f` is cellular are arguments of the definition `cwComplex`, so they are needed to state the results on it. Kept: `Y` Hausdorff in `t2Space` (`X` a point: `C_f = Y`); finiteness of `X` (`Y` a point, `X = ℕ` discrete: infinitely many 1-cells); finiteness of `Y` (`X` a point, `Y = ℕ` discrete).
- Q4 Section variables: checked — `t2Space` omits the CW structure of `Y` and the cellularity of `f`.
- Q5 Proofs of at most 50 lines: checked — all are under 30 lines.


The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
