WAITING FOR: claude/principal-classification and claude/equivariant-extension-cw, both on main. The branch contains both. Delete this line and rebase before opening.
Title: feat: the classification of principal bundles over CW complexes

Roadmap: CharacteristicClasses

This PR proves that principal `G`-bundles over a Hausdorff CW complex `X` are classified by homotopy classes of maps `X → BG`, for every topological group `G`, with `BG` Milnor's classifying space. Target: `TauCetiRoadmap/CharacteristicClasses/README.md`, §1.1b (C1.1b): "construct an extension cell by cell" of a prescribed equivariant map to `EG`, "Construct the induced classifying map f:X→BG and the actual principal-bundle isomorphism P≃f*EG in charts", and the bijection of `[X,BG]` with isomorphism classes of principal `G`-bundles, "including empty/disconnected CW bases".

- `exists_milnorTotalSpace_eqOn_of_relCWComplex`: over a relative CW complex `(X, A)`, an equivariant map to `EG` given over `A` extends over `X`.
- `exists_equiv_pullback_of_cwComplex`: every principal `G`-bundle over `X` is a pullback of Milnor's bundle.
- `isNumerable_of_cwComplex`: every principal `G`-bundle over `X` is numerable. So `NumerablePrincipalBundle.homotopyClassEquiv` and its naturality statements apply to all principal `G`-bundles over `X`.
- `existsUnique_homotopyClass_of_cwComplex`: for every principal `G`-bundle `P` over `X` there is exactly one homotopy class of maps `f : X → BG` with `P ≃ f^*EG`.

Numerability is a consequence of the classifying map here, not an input: the paracompactness of CW complexes, which is not on main, is not needed. The roadmap states this for Hausdorff groups; the hypothesis is not needed.

Not here: the recognition theorem for universal bundles over CW complexes, and the comparison with the model for discrete groups.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has neither principal bundles nor Milnor's join.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — no classification of principal bundles over CW complexes on main or in open PRs was found. `exists_milnorTotalSpace_eqOn_of_relCWComplex` is the case `Z = EG` of `exists_equivariantMap_eqOn_of_relCWComplex`, stated because the roadmap asks for it.
- Q3 Hypotheses: declined — `[T2Space X]` and `[IsTopologicalGroup G]` are inherited from the extension over cells and from the pullback equivalences; I have neither proofs without them nor counterexamples.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 10 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
