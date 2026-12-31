WAITING FOR: claude/unreduced-mayer-vietoris and claude/unreduced-homology, both on main. Delete this line before opening.
Title: feat: the Mayer–Vietoris sequence in unreduced homology

Roadmap: GeneralizedCohomology

For a Hausdorff CW complex `X` which is the union of two subcomplexes `A` and `B`, this PR proves that `Eₙ₊₁(A) ⊞ Eₙ₊₁(B) → Eₙ₊₁(X) → Eₙ(A ∩ B) → Eₙ(A) ⊞ Eₙ(B) → Eₙ(X)` is exact for every unreduced homology theory with values in an abelian category. Target: `TauCetiRoadmap/GeneralizedCohomology/README.md`, "1.3 Cofibers and open covers (G1.3)": "derive Mayer–Vietoris with the ordered-cover map `(restriction,−restriction)`"; this is its homological form.

- `UnreducedHomologyTheory.exact_mayerVietoris`: exactness at the three middle terms, with maps `(a, b) ↦ a + b` and `c ↦ (c, -c)`.
- `UnreducedHomologyTheory.mayerVietorisδ`: the connecting map `Eₙ₊₁(X) ⟶ Eₙ₊₁(X, B) ≅ Eₙ₊₁(A, A ∩ B) ⟶ Eₙ(A ∩ B)`, with no sign. `op_mayerVietorisδ`: it is that of the opposite cohomology theory.
- `mayerVietorisδ_swap`, `mayerVietorisδ_naturality`, `Hom.mayerVietorisδ_comm`: the swap rule and naturality.

Not here: open covers.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has no homology theories on CW pairs with this sequence.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — everything is deduced from the cohomological statements with values in the opposite category. Searches as for the cohomological PR: "Mayer–Vietoris" in the titles of the open PRs, and `mayerVietoris` on main, where the sequences for singular homology are for open covers.
- Q3 Hypotheses: checked — as in cohomology: `X = A ∪ B` is needed for excision, by which the connecting map is defined.
- Q4 Section variables: checked — `A ∪ B = X` enters only after the two maps which do not need it.
- Q5 Proofs of at most 50 lines: checked — all are below 50 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
