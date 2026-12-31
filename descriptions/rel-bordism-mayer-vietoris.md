Title: feat: the Mayer–Vietoris sequence for unoriented bordism
WAITING on `claude/rel-bordism-excision`. Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

If a space `X` is the union of the interiors of `A` and `B`, this PR proves that the sequence

`⋯ → 𝔑ₙ₊₁(X) → 𝔑ₙ(A ∩ B) → 𝔑ₙ(A) × 𝔑ₙ(B) → 𝔑ₙ(X) → ⋯ → 𝔑₀(X) → 0`

is exact. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "3.3 Boundary and homology theory (B2.3)": "pair/triple long exact sequences, excision and Mayer–Vietoris with their actual witness maps".

- `BordismGroup.interToProd`, `c ↦ (c, c)`, and `BordismGroup.prodToSpace`, `(a, b) ↦ a - b`.
- `BordismGroup.mayerVietorisBoundary`: the connecting homomorphism `𝔑ₙ₊₁(X) → 𝔑ₙ₊₁(X, A) ≃ 𝔑ₙ₊₁(B, A ∩ B) → 𝔑ₙ(A ∩ B)`; `mayerVietorisBoundary_map`: it is natural.
- `exact_mayerVietorisBoundary_interToProd`, `exact_interToProd_prodToSpace`, `exact_prodToSpace_mayerVietorisBoundary`, `prodToSpace_surjective`: exactness.

The proof uses excision and the sequences of the pairs `(X, A)` and `(B, A ∩ B)`.

Not here: signs of the connecting homomorphism, which are invisible for unoriented bordism.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has only `SingularManifold`, for closed manifolds. The open proposal leanprover-community/mathlib4#31350 is about closed manifolds as well.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the absolute `BordismCycle`, `Bordism` and nothing relative: searched for `RelBordism`, `RelativeBordism`, `Relative` in `Geometry/Manifold/Bordism` and "relative cycle". Searched the open PRs for relative bordism, relative cobordism, relative cycle bordism, bordism pair and bordism excision: nothing. Mayer–Vietoris sequences on main are for singular homology and for cohomology theories.
- Q3 Hypotheses: checked — the interiors cover: `X = ℝ`, `A = (-∞, 0]`, `B = (0, ∞)`. The intersection is empty, and `𝔑₀(A) × 𝔑₀(B) → 𝔑₀(X)` is not injective.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all proofs are at most 50 lines, not counting the statement.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
