Title: feat: define the unoriented bordism groups of a pair
WAITING on `claude/rel-bordism-trans` and `claude/bordism-group`. Delete this line and rebase on main before opening.

Roadmap: TangentialBordism

This PR defines the unoriented bordism groups `RelBordismGroup n X A` of a pair, for any subset `A` of a space `X`. Target: `TauCetiRoadmap/TangentialBordism/README.md`, "3.1 Bordism quotient (B2.1)": "Prove all abelian group laws, pushforward identity/composition and homotopy invariance", and "the parameter and pair versions are constructed here from B1"; also the check of "3.3 Boundary and homology theory (B2.3)" "For (X,X), every relative group is 0", and `TauCetiRoadmap/TangentialBordism/README.md`, "2.5 Relative cycles (B1.3)", "For X=A every relative class becomes zero".

- Relative cycles up to relative bordism form an abelian group under disjoint union, and every element is its own inverse. `mk_eq_zero_iff`: a class is zero exactly when the cycle bounds.
- `map`: a map of pairs induces a homomorphism, with `map_id`, `map_comp` and `map_map`. `mapSubtype S A` is the case of the inclusion of a subspace, from the group of `(S, S ∩ A)` to that of `(X, A)`, with `mapSubtype_map`: it is natural. It is the homomorphism of excision and of the sequence of a triple. Maps homotopic through maps of pairs induce the same homomorphism (`map_eq_of_homotopy`).
- `mk_eq_zero_of_forall_mem`: a cycle that goes to `A` is zero; so the groups of `(X, X)` are zero.
- `ofAbsolute`: the natural homomorphism from `BordismGroup n X`. It is zero on classes from `A`.

As for `BordismGroup`, the manifolds range over `Type u`, and the group of `X : Type v` lies in `Type (max (u + 1) v)`.

Not here: Section 3.1 of the roadmap wants the quotient over the small representatives of B1. Here it is over all cycles in `Type u`; the comparison is a separate PR. Also not here: the boundary homomorphism and the exact sequence, smallness (Section 2.6 of the roadmap), other structures.

Quality pass:
- Q1 Mathlib duplicates: checked — Mathlib has only `SingularManifold`, for closed manifolds. The open proposal leanprover-community/mathlib4#31350 is about closed manifolds as well.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — main has the absolute `BordismCycle`, `Bordism` and nothing relative: searched for `RelBordism`, `RelativeBordism`, `Relative` in `Geometry/Manifold/Bordism` and "relative cycle". Searched the open PRs for relative bordism, relative cobordism, relative cycle bordism, bordism pair and bordism excision: nothing.
- Q3 Hypotheses: checked — `mk_eq_zero_of_isEmpty`: a point, for `A` empty. `mk_eq_zero_of_forall_mem`: the same. `mk_eq_mk_of_diffeomorph` without compatibility of the maps: two points in different components of `X`. `map_eq_of_homotopy`, the homotopy stays in `B` on `A`: the identity and a constant map of `([0, 1], {0, 1})` in degree one. `lift`: the number of points is not a function of the class. `map_map`, the maps agree: two maps from a point to two points.
- Q4 Section variables: checked — no change.
- Q5 Proofs of at most 50 lines: checked — all are under 20 lines.

The code and this description were written by Claude (Opus 5.6) at the direction of Luuk Stehouwer.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_01Pdu2HTE4BXbK6MMP9UBkRT
