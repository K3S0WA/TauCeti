WAITING FOR: claude/equivariant-extension-cw on main. The branch contains it. Delete this line and rebase before opening.
Title: feat: recognition of universal principal bundles over CW complexes

Roadmap: CharacteristicClasses

This PR characterizes the right `G`-spaces to which equivariant maps from principal `G`-bundles over relative CW complexes always extend, for every group `G` with a topology for which inversion is continuous. Target: `TauCetiRoadmap/CharacteristicClasses/README.md`, §1.1b (C1.1b): "For a nonempty principal G-bundle E→B prove that this relative-CW equivariant extension property holds iff E is path connected with all homotopy groups trivial: necessity tests trivial G-bundles over (D^(n+1),S^n), and sufficiency repeats the associated-section construction".

- `PrincipalBundle.forall_subsingleton_homotopyGroup_iff_forall_exists_equivariantMap`: a nonempty right `G`-space `Z` is path connected with all homotopy groups trivial if and only if, for every principal `G`-bundle over a relative CW complex `(X, A)`, every equivariant map to `Z` given over `A` extends over `X`.
- `forall_nullhomotopic_sphere_iff`: a nonempty space is path connected with all homotopy groups trivial if and only if every map to it from a sphere `S^(n-1)`, `n ≥ 0`, is null-homotopic. The homotopies are free. `forall_nullhomotopic_sphere_succ_iff` is the statement for one homotopy group of a path-connected space.

The proof of necessity follows the roadmap: an equivariant map from the trivial bundle over the disk is a map from the disk. The second statement follows from the description on main of the free homotopy classes of maps from a sphere as orbits of the fundamental group. The space `Z` need not be the total space of a principal bundle.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no principal bundles, and no relation between free null-homotopies of maps from spheres and homotopy groups was found.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has that maps from a CW complex to a path connected space are null-homotopic when the homotopy groups in the dimensions of its cells vanish (`homotopic_const_of_subsingleton_homotopyGroup`), which is one direction of the statement on spheres; the converse was not found. The relative CW structure of the disk (`diskRelCWComplex`) and the extension criterion for maps from spheres are used from main. No recognition theorem for universal bundles was found on main or in open PRs.
- Q3 Hypotheses: declined — `[Nonempty Z]` is needed: for empty `Z` there is no map to extend unless `X` is empty, so the extension property holds, while for `n = 0` the map from the empty sphere is not null-homotopic. `[T2Space X]` in the extension property comes from the extension over cells; I did not try to remove it.
- Q4 Section variables: checked — the lemma on trivial bundles omits the continuity of inversion.
- Q5 Proofs of at most 50 lines: checked — all are under 40 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
