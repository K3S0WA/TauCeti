# Obstruction to the strict Simpson Corollary 8.1.7 statement

## Result

The requested strict statement is false in `Type` under GCH for every candidate regular
threshold. I did not prove Corollary 8.1.7 and did not assemble
`exists_rlp_closedPresentation_succ_two_pow` from it. Instead I committed a complete formal
counterexample and an ordinary-import consumer.

Worktree: `/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-transfinite-projective`
Branch: `pr/cardinal-hom-bound`
Base: `3173629fe944a862a87455eeeda4622992a4e9b3`
Committed head: `9dff0d6ae301400ef6b9519cfd9f56e77dc5e523` (clean)

Committed sources:
- `TauCeti/CategoryTheory/Presentable/HomBoundCounterexample.lean`
- `TauCeti/CategoryTheory/Presentable/HomBoundCounterexampleChecks.lean`

The declaration `CategoryTheory.not_exists_simpson_strict_hom_bound_type` proves that global GCH
implies the negation of the full existential statement, including
`IsCardinalLocallyPresentable (Type u) κ`.

## Arithmetic

Fix a regular cardinal κ and put δ = ℵ_(κ.ord + κ.ord). Normality of aleph and cofinality of
ordinal addition give cf δ = κ, and κ < δ. Set λ = κ⁺, μ = δ⁺, X = κ.ord.ToType, and
Y = δ.ord.ToType. Then λ and μ are regular, κ < λ and κ < μ. By Mathlib's characterization of
presentable types, X is λ-presentable and Y is μ-presentable.

Assume GCH at δ, namely 2^δ = δ⁺. König's theorem and elementary cardinal multiplication give
both bounds in the equality

  |Hom(X,Y)| = δ^κ = δ⁺.

For the upper bound use δ^κ ≤ (2^δ)^κ = 2^(δ·κ) = 2^δ; for the lower bound use
δ < δ^(cf δ) = δ^κ. Independently,

  μ^λ = (δ⁺)^(κ⁺) = (2^δ)^(κ⁺) = 2^(δ·κ⁺) = 2^δ = δ⁺.

Consequently |Hom(X,Y)| = μ^λ, so `HasCardinalLT (X ⟶ Y) (μ ^ λ)` is false. Global GCH supplies
the required identity at this δ for every κ. The implementation uses `TypeCat.homEquiv` to count
bundled type morphisms exactly, without shrinking or weakening `HasCardinalLT`.

For example, κ = ℵ₀ gives δ = ℵ_(ω+ω), λ = ℵ₁, μ = δ⁺; under GCH both sides are δ⁺.

## Checks on the committed sources

All Lean/Lake invocations used the required `tauceti.py --repo ABSOLUTE_WORKTREE` wrapper and
pinned toolchain, with df checks before builds/replays (19 GiB available).

- Named `lake build --wfail` of both modules: PASS, 2,572 jobs.
- Exact-source `lake env lean -DwarningAsError=true` replay of both committed files: PASS.
- Actual TauCetiTools `long_lines.py`: PASS.
- Exact-base `lake lint -- --base 3173629fe944a862a87455eeeda4622992a4e9b3`: PASS;
  2 changed modules, 10 declarations, 13 environment linters, no findings, +193/-0.
- Native LocalAxioms: 10 compiled declarations, 0 violations.
- Ordinary-import public signature/axiom audit: all 9 reports contain only
  `propext`, `Classical.choice`, `Quot.sound`; consumer included.
- Focused compiled-artifact isModule: both modules opt into the module system.
- Conservative declaration spans: main maximum 43 lines, consumer 11; files 155 and 38 lines.
- Forbidden-construct scan and `git diff --check`: PASS.

Final source SHA-256:
- main `c79bd0766c77f5b0d604891b96070ea61e5bebd51ece1abdfcab5c97510750ec`
- consumer `1e1118dd0e649be851711b33128a663e85d5576b102392eaa50ff10fcc447301`

No full verifier, push, PR, issue, comment, or edit outside `TauCeti/` was performed.
