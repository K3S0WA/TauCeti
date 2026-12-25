# Non-strict hom-cardinality estimate and lifting consumer

## Result and exact revision

Worktree: `/workspace/nucleus/work/projects/p-674ace07795d4dcf921e60183e6a98fd/verify-transfinite-projective`
Branch: `pr/cardinal-hom-bound-le`
Allocated base: `9dff0d6ae301400ef6b9519cfd9f56e77dc5e523`
Committed head: `86a175ce625908e71d2fff884d3231d844af3ee5` (clean).

Only these TauCeti sources were added, 366 lines total:
- `TauCeti/CategoryTheory/Presentable/HomBound.lean` (235 lines)
- `TauCeti/CategoryTheory/Presentable/HomBoundLifting.lean` (75 lines)
- `TauCeti/CategoryTheory/Presentable/HomBoundChecks.lean` (56 lines)

`CategoryTheory.exists_regular_hom_cardinal_le` proves, for `C : Type u` with `Category.{w} C` and `IsLocallyPresentable.{w} C`, an existential regular `κ`, local `κ`-presentability, and for every regular `lam μ` strictly above `κ`, every `lam`-presentable `X` and `μ`-presentable `Y`, exactly
`Cardinal.mk (X ⟶ Y) ≤ μ ^ lam`.
This is not the refuted strict Simpson statement.

## Proof

1. Choose a small strong generator `P` at an initial local-presentability cardinal. Uniformize the small family `uliftCoyoneda` on `P`, then enlarge once exponentially so that the initial and uniformization cardinals are both sharply below the final regular threshold (`exists_regular_uliftCoyoneda_uniformization`).
2. For a `κ`-accessible `F : C ⥤ Type w` preserving `κ`-presentables, apply `uniformization_aux` at `θ = (μ^κ)⁺`. The arithmetic lemma `sharplyLT_succ_power` proves `κ ≺ θ`: if `α < κ` and `β ≤ μ^κ`, then `β^α ≤ (μ^κ)^α = μ^(κ*α) ≤ μ^κ`. Type presentability turns the resulting strict bound at `θ` into exactly `Cardinal.mk (F.obj Y) ≤ μ^κ`.
3. For fixed `Y`, induct on `P.colimitsCardinalClosure lam`. Generator maps use step 2, isomorphisms use `Iso.homCongr`, and a colimit presentation injects maps out of the colimit into the product of component hom types. `Cardinal.prod_le_prod`, `prod_const'`, and `lam*lam=lam` give `Cardinal.mk (X ⟶ Y) ≤ μ^lam`.
4. The strong-generator equality supplies the required closure membership for every `lam`-presentable object. `homBoundCardinal` and `homBoundCardinal_spec` expose a chosen witness for elimination; `Equiv.ulift` makes the universe handling explicit.

## Right-lifting assembly

`MorphismProperty.exists_rlp_closedPresentation_succ_two_pow_of_hom_bound` has no hom-estimate hypothesis. It applies the non-strict bound at `lam`, obtaining `|Hom| ≤ lam^lam = 2^lam`, strictly below `(2^lam)⁺`, and feeds the existing `exists_rlp_closedPresentation_succ_two_pow`. It explicitly requires `1 ≤ mu` and input stages that are `lam`-presentable; output stages are only `(2^lam)⁺`-presentable. Thus it does not make the invalid inference from `≤ κ` to `< κ` and does not claim the original strict corollary.

`HomBoundConsumer.exists_type_hom_cardinal_le` is the exact ordinary-import `Type u` consumer. `HomBoundConsumer.type_rlp_presentation` applies the lifting theorem in `Type u` with no hom estimate.

## Checks on the exact committed content

- Named `lake build --wfail` of all three modules: PASS, 2,646 jobs.
- Warning-fatal replay of each of the three absolute source paths: PASS (empty logs).
- Exact-base `lake lint -- --base 9dff0d6ae301400ef6b9519cfd9f56e77dc5e523`: PASS; 3 modules, 14 declarations, 13 environment linters, no findings; `+366/-0`, only the three files.
- Actual TauCetiTools `long_lines.py`: PASS. `git diff --check` and forbidden-construct scan: PASS. Every declaration is below 50 source lines; all files are below 1,250 lines and the increment is below 1,000.
- Native LocalAxioms: 14 compiled declarations, 0 violations.
- Ordinary-import public axiom audit: all 14 reports contain only `propext`, `Classical.choice`, `Quot.sound`.
- Focused compiled-artifact isModule: all 3 modules pass.
- Disk stayed at 19 GiB available, above the required thresholds.

Source SHA-256:
- HomBound: `f52fec92861643a7484a332d6b22cd505d3ab0583362b58180bda46ea1e3ad5f`
- HomBoundLifting: `da1c30f77a79798134820f4a4b62db7e5b1df96733dba301807967a4a765a86e`
- HomBoundChecks: `5bc8168c799ac9670660dd673c0106e9d739f595c3f52de42d4132e74e22d7ea`

No full verifier, push, PR, issue, comment, or edit outside `TauCeti/` in the allocated worktree was performed. Corollary 8.7.7, cell concatenation, Proposition 9.9.3, and model packaging are outside this result.
