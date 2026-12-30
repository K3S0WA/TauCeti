# Declaration-specific quality pass

HEAD `0a42e562c6f458c644c0e61842e3a7853f954bce`; exact base `66a97bea044698a243b69e14ccddb6eb0f52fe4e`; 83 changed declarations (47 public, 36 private).
The inventory comes from added/deleted diff spans and therefore includes proof-only edits.

Quality pass:
- Q1 Mathlib duplicates: checked — every declaration below has name and statement/proof-term searches over the full pinned Mathlib source. Rule 30 is independently exhaustive: all 64 qualifying goals, 88 `have` proof terms, and every explicit `have` proposition have complete-expression full-text searches, with no fixed vocabulary or three-term cap. `IsLocalDiffeomorph.preimage_interior` is reused, not copied; the final `ContMDiff` statement searches were refreshed after the smoothness generalization.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — every declaration below has current-tree and exact-base searches plus an open-PR API query for its name or statement terms. The same 213 Rule-30 goal/proposition/proof-term items have current and exact-base complete-expression searches. The exact open-PR hits are logged; overlapping ball-exterior work is #70405 or #70406, with no #70405 repair content imported. The final `ContMDiff` open-PR query is attached to every declaration whose current statement uses it.
- Q3 Hypotheses: declined — every elaborated declaration type and every `Meta.forallTelescope` binder are reproduced below, including explicit arrow binders and inherited instance hypotheses. No checked counterexample is claimed for retained mathematical/typeclass hypotheses; parameters of displayed objects are identified as needed to state the declaration.
- Q4 Section variables: checked — all changed modules and the environment type/binder probe replayed with warnings as errors; binder names, kinds and types come from local declarations rather than pretty-print parsing, and the unused-section-variable linters passed.
- Q5 Proofs of at most 50 lines: checked — recomputed for all 83 declarations; maximum span 47 lines, no exceptions.

Evidence: `reuse-final-local.log`, `statement-search-refresh.log`, `quality-searches.json`, `open-pr-searches.log`, `open-pr-searches.json`, `DeclarationTypes.lean`, `parse_declaration_types.py`, `elaborated-types.json`, `DECLARATIONS.md`, `subgoal-inventory.json`, `subgoal-searches.json`, `subgoal-searches.log`, `subgoal-validation.json`, and `subgoal-hit-review.md`. The Rule-30 validator reconciles all 88 source `have` occurrences and proves empty unsearched-goal/`have` sets for the 64 qualifying declarations. Open-PR searches are GitHub issue/PR text searches, not an unqualified claim to have read every unrelated PR diff. Exact-name hits and all mathematically relevant overlaps were checked; the generic broad-term hits are listed without being misrepresented as duplicates.


## 1. `isOpen_ballExterior_sdiff_range`

`TauCeti/Geometry/Manifold/Boundary/BallExterior.lean:185–189`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X] {φ : E → X} {r : ℝ}
  [inst_2 : NormedSpace ℝ E] [ProperSpace E] [T2Space X],
  Topology.IsOpenEmbedding φ → 0 < r → IsOpen (TauCeti.ballExterior φ r \ Set.range fun u => φ (r • ↑u))
```
Lean binder metadata: 11 total, 6 non-instance, 5 instance.
- Q1 checked — full-Mathlib searches for ['isOpen_ballExterior_sdiff_range', 'ballExterior']; hits and commands are in `reuse-final-local.log` §1. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['isOpen_ballExterior_sdiff_range', 'ballExterior'], plus open-PR queries. Nonzero open-PR hits: {'isOpen_ballExterior_sdiff_range': [70405, 70406], 'ballExterior': [70406, 70405]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse: not applicable — recomputed declaration span 5 ≤ 5 lines; declaration-specific Q1/Q2 searches above still apply.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'NormedSpace ℝ E', 'ProperSpace E', 'T2Space X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 5 lines (limit 50).

## 2. `_root_.TauCeti.contMDiff_sphereBicollar`

`TauCeti/Geometry/Manifold/Boundary/BallExterior.lean:233–243`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X] {φ : E → X} {r : ℝ} {n : ℕ}
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] {F : Type u_3} {H : Type u_4}
  [inst_4 : NormedAddCommGroup F] [inst_5 : NormedSpace ℝ F] [inst_6 : TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [inst_7 : ChartedSpace H X] {k : WithTop ℕ∞},
  ContMDiff (modelWithCornersSelf ℝ E) I k φ →
    ContMDiff ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))).prod (modelWithCornersSelf ℝ ℝ)) I k
      (TauCeti.sphereBicollar φ r)
```
Lean binder metadata: 18 total, 10 non-instance, 8 instance.
- Q1 checked — full-Mathlib searches for ['contMDiff_sphereBicollar', 'sphereBicollar', 'ContMDiff']; hits and commands are in `reuse-final-local.log` §2. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['contMDiff_sphereBicollar', 'sphereBicollar', 'ContMDiff'], plus open-PR queries. Nonzero open-PR hits: {'sphereBicollar': [70406, 70405], 'ContMDiff': [75307, 75678, 75322, 74476, 70711, 69141, 74116, 73713, 72026, 75650, 74040, 74077, 70404, 70691, 74434, 74160, 69595, 75627, 74157, 72023, 73524, 73226, 73438, 75414, 74324, 73613, 73558, 73431, 75877, 47310, 74663, 38736, 64885, 74037, 70406, 73005, 74573, 55038, 75714, 46346, 64855, 38919, 70405, 71416, 74068, 73306, 74159, 72891, 75391, 69421]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 11-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 1/1 `have`s; 3 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d002-goal`: `ContMDiff ((𝓡 n).prod 𝓘(ℝ)) I k (sphereBicollar φ r)`; queries {'mathlib': 'q0001-mathlib', 'current': 'q0002-current', 'base': 'q0003-base'}.
  - `have h` at line 238: proposition `sphereBicollar φ r = φ ∘ fun q : sphere (0 : E) 1 × ℝ ↦ (r * Real.exp q.2) • (q.1 : E)` searched as `d002-have-238-h-1-prop` with queries {'mathlib': 'q0004-mathlib', 'current': 'q0005-current', 'base': 'q0006-base'}; complete proof term `funext (sphereBicollar_apply φ r)` searched as `d002-have-238-h-1-term` with queries {'mathlib': 'q0007-mathlib', 'current': 'q0008-current', 'base': 'q0009-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'n (implicit) : ℕ', 'F (implicit) : Type u_3', 'H (implicit) : Type u_4', 'I (implicit) : ModelWithCorners ℝ F H', 'k (implicit) : WithTop ℕ∞', 'hφ (explicit) : ContMDiff (modelWithCornersSelf ℝ E) I k φ']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'NormedAddCommGroup F', 'NormedSpace ℝ F', 'TopologicalSpace H', 'ChartedSpace H X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 11 lines (limit 50).

## 3. `_root_.TauCeti.isLocalDiffeomorph_sphereBicollar`

`TauCeti/Geometry/Manifold/Boundary/BallExterior.lean:250–269`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X] {φ : E → X} {r : ℝ} {n : ℕ}
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] {F : Type u_3} {H : Type u_4}
  [inst_4 : NormedAddCommGroup F] [inst_5 : NormedSpace ℝ F] [inst_6 : TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [inst_7 : ChartedSpace H X] {k : WithTop ℕ∞},
  IsLocalDiffeomorph (modelWithCornersSelf ℝ E) I k φ →
    k ≤ ↑⊤ →
      r ≠ 0 →
        IsLocalDiffeomorph ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))).prod (modelWithCornersSelf ℝ ℝ)) I k
          (TauCeti.sphereBicollar φ r)
```
Lean binder metadata: 20 total, 12 non-instance, 8 instance.
- Q1 checked — full-Mathlib searches for ['isLocalDiffeomorph_sphereBicollar', 'sphereBicollar', 'IsLocalDiffeomorph']; hits and commands are in `reuse-final-local.log` §3. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['isLocalDiffeomorph_sphereBicollar', 'sphereBicollar', 'IsLocalDiffeomorph'], plus open-PR queries. Nonzero open-PR hits: {'isLocalDiffeomorph_sphereBicollar': [70406, 70405], 'sphereBicollar': [70406, 70405], 'IsLocalDiffeomorph': [74573, 69595, 70405, 73226, 66794, 70406, 59996, 38919, 38736, 73220, 73189, 70404, 72026, 72891, 68988]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 20-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 3/3 `have`s; 7 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d003-goal`: `IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) I k (sphereBicollar φ r)`; queries {'mathlib': 'q0010-mathlib', 'current': 'q0011-current', 'base': 'q0012-base'}.
  - `have this (anonymous)` at line 255: proposition `FiniteDimensional ℝ E` searched as `d003-have-255-this-1-prop` with queries {'mathlib': 'q0013-mathlib', 'current': 'q0014-current', 'base': 'q0015-base'}; complete proof term `.of_fact_finrank_eq_succ n` searched as `d003-have-255-this-1-term` with queries {'mathlib': 'q0016-mathlib', 'current': 'q0017-current', 'base': 'q0018-base'}.
  - `have h` at line 258: proposition `sphereBicollar φ r = φ ∘ L ∘ polar` searched as `d003-have-258-h-2-prop` with queries {'mathlib': 'q0019-mathlib', 'current': 'q0020-current', 'base': 'q0021-base'}; complete proof term `funext fun p ↦ by simp only [sphereBicollar_apply, Function.comp_apply, polar_apply, L, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.smulOfNeZero_apply, smul_smul] rw [mul_assoc, ← Real.exp_add, add_sub_cancel]` searched as `d003-have-258-h-2-term` with queries {'mathlib': 'q0022-mathlib', 'current': 'q0023-current', 'base': 'q0024-base'}.
  - `have hL` at line 263: proposition `IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) k L` searched as `d003-have-263-hL-3-prop` with queries {'mathlib': 'q0025-mathlib', 'current': 'q0026-current', 'base': 'q0027-base'}; complete proof term `fun x ↦ by simpa using (L.toPartialDiffeomorph (n := k)).isLocalDiffeomorphAt _ _ _ (x := x) (by simp)` searched as `d003-have-263-hL-3-term` with queries {'mathlib': 'q0028-mathlib', 'current': 'q0029-current', 'base': 'q0030-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'n (implicit) : ℕ', 'F (implicit) : Type u_3', 'H (implicit) : Type u_4', 'I (implicit) : ModelWithCorners ℝ F H', 'k (implicit) : WithTop ℕ∞', 'hφd (explicit) : IsLocalDiffeomorph (modelWithCornersSelf ℝ E) I k φ', 'hk (explicit) : k ≤ ↑⊤', 'hr (explicit) : r ≠ 0']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'NormedAddCommGroup F', 'NormedSpace ℝ F', 'TopologicalSpace H', 'ChartedSpace H X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 20 lines (limit 50).

## 4. `C`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:64–64`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
{E : Type u_1} → {X : Type u_2} → [NormedAddCommGroup E] → (E → X) → ℝ → Set X
```
Lean binder metadata: 5 total, 4 non-instance, 1 instance.
- Q1 checked — full-Mathlib searches for ['ballExterior']; hits and commands are in `reuse-final-local.log` §4. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['ballExterior'], plus open-PR queries. Nonzero open-PR hits: {'ballExterior': [70406, 70405]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse: not applicable — recomputed declaration span 1 ≤ 5 lines; declaration-specific Q1/Q2 searches above still apply.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'φ (explicit) : E → X', 'r (explicit) : ℝ']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 1 lines (limit 50).

## 5. `S`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:66–66`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
(E : Type u_3) → [NormedAddCommGroup E] → Set E
```
Lean binder metadata: 2 total, 1 non-instance, 1 instance.
- Q1 checked — full-Mathlib searches for ['Metric.sphere']; hits and commands are in `reuse-final-local.log` §5. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['Metric.sphere'], plus open-PR queries. Nonzero open-PR hits: {'Metric.sphere': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse: not applicable — recomputed declaration span 1 ≤ 5 lines; declaration-specific Q1/Q2 searches above still apply.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (explicit) : Type u_3']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 1 lines (limit 50).

## 6. `f`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:68–68`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
{E : Type u_1} →
  {X : Type u_2} →
    [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → (E → X) → ℝ → ↑(Topology.IsOpenEmbedding.S✝ E) → X
```
Lean binder metadata: 7 total, 5 non-instance, 2 instance.
- Q1 checked — full-Mathlib searches for ['fun u ↦ φ (r •']; hits and commands are in `reuse-final-local.log` §6. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['fun u ↦ φ (r •'], plus open-PR queries. Nonzero open-PR hits: {'fun u ↦ φ (r •': [70406, 72891]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse: not applicable — recomputed declaration span 1 ≤ 5 lines; declaration-specific Q1/Q2 searches above still apply.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'φ (explicit) : E → X', 'r (explicit) : ℝ', 'a._@._internal._hyg.0 (explicit) : ↑(Topology.IsOpenEmbedding.S✝ E)']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'InnerProductSpace ℝ E']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 1 lines (limit 50).

## 7. `ballExteriorChartedSpaceOfHalfSpace`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:73–79`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
{E : Type u_1} →
  {X : Type u_2} →
    {n : ℕ} →
      [inst : NormedAddCommGroup E] →
        [inst_1 : TopologicalSpace X] →
          [inst_2 : InnerProductSpace ℝ E] →
            [Fact (Module.finrank ℝ E = n + 1)] →
              [T2Space X] →
                [ChartedSpace (EuclideanHalfSpace (n + 1)) X] →
                  {φ : E → X} →
                    {r : ℝ} →
                      Topology.IsOpenEmbedding φ →
                        0 < r → ChartedSpace (EuclideanHalfSpace (n + 1)) ↑(TauCeti.ballExterior φ r)
```
Lean binder metadata: 13 total, 7 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['ballExteriorChartedSpaceOfHalfSpace', 'ballExterior', 'sideChartedSpaceOfCharts']; hits and commands are in `reuse-final-local.log` §7. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['ballExteriorChartedSpaceOfHalfSpace', 'ballExterior', 'sideChartedSpaceOfCharts'], plus open-PR queries. Nonzero open-PR hits: {'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405], 'sideChartedSpaceOfCharts': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 7-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 1/1 `have`s; 3 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d007-goal`: `ChartedSpace (EuclideanHalfSpace (n + 1)) (TauCeti.ballExterior φ r)`; queries {'mathlib': 'q0031-mathlib', 'current': 'q0032-current', 'base': 'q0033-base'}.
  - `have this (anonymous)` at line 75: proposition `FiniteDimensional ℝ E` searched as `d007-have-75-this-1-prop` with queries {'mathlib': 'q0013-mathlib', 'current': 'q0014-current', 'base': 'q0015-base'}; complete proof term `.of_fact_finrank_eq_succ n` searched as `d007-have-75-this-1-term` with queries {'mathlib': 'q0016-mathlib', 'current': 'q0017-current', 'base': 'q0018-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 7 lines (limit 50).

## 8. `ballExteriorChartedSpaceOfHalfSpace_chartAt`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:82–95`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} (hφ : Topology.IsOpenEmbedding φ)
  (hr : 0 < r) (x : ↑(Topology.IsOpenEmbedding.C✝ φ r)),
  chartAt (EuclideanHalfSpace (n + 1)) x =
    if h : ↑x ∈ Set.range (Topology.IsOpenEmbedding.f✝ φ r) then TauCeti.IsBicollar.collarChart ⋯ ⋯ (Exists.choose h)
    else TauCeti.IsBicollar.offRangeChart ⋯ x h (chartAt (EuclideanHalfSpace (n + 1)) ↑x)
```
Lean binder metadata: 14 total, 8 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['ballExteriorChartedSpaceOfHalfSpace_chartAt', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior', 'collarChart']; hits and commands are in `reuse-final-local.log` §8. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['ballExteriorChartedSpaceOfHalfSpace_chartAt', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior', 'collarChart'], plus open-PR queries. Nonzero open-PR hits: {'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405], 'collarChart': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 14-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 1/1 `have`s; 3 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d008-goal`: `letI : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr chartAt (EuclideanHalfSpace (n + 1)) x = if h : (x : X) ∈ range (f φ r) then IsBicollar.collarChart (n := n) (TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr) (hφ.isBicollar_sphereBicollar hr) h.choose else IsBicollar.offRangeChart (n := n) (hφ.isOpen_ballExterior_sdiff_range hr) x h (chartAt (EuclideanHalfSpace (n + 1)) (x : X))`; queries {'mathlib': 'q0034-mathlib', 'current': 'q0035-current', 'base': 'q0036-base'}.
  - `have this (anonymous)` at line 93: proposition `FiniteDimensional ℝ E` searched as `d008-have-93-this-1-prop` with queries {'mathlib': 'q0013-mathlib', 'current': 'q0014-current', 'base': 'q0015-base'}; complete proof term `.of_fact_finrank_eq_succ n` searched as `d008-have-93-this-1-term` with queries {'mathlib': 'q0016-mathlib', 'current': 'q0017-current', 'base': 'q0018-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r', 'x (explicit) : ↑(Topology.IsOpenEmbedding.C✝ φ r)']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 14 lines (limit 50).

## 9. `isManifold_ballExteriorChartedSpaceOfHalfSpace`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:99–112`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} {k : WithTop ℕ∞}
  [IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) k X] (hφ : Topology.IsOpenEmbedding φ),
  IsLocalDiffeomorph (modelWithCornersSelf ℝ E) (modelWithCornersEuclideanHalfSpace (n + 1)) k φ →
    k ≤ ↑⊤ → ∀ (hr : 0 < r), IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) k ↑(TauCeti.ballExterior φ r)
```
Lean binder metadata: 17 total, 10 non-instance, 7 instance.
- Q1 checked — full-Mathlib searches for ['isManifold_ballExteriorChartedSpaceOfHalfSpace', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior', 'IsLocalDiffeomorph']; hits and commands are in `reuse-final-local.log` §9. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['isManifold_ballExteriorChartedSpaceOfHalfSpace', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior', 'IsLocalDiffeomorph'], plus open-PR queries. Nonzero open-PR hits: {'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405], 'IsLocalDiffeomorph': [74573, 69595, 70405, 73226, 66794, 70406, 59996, 38919, 38736, 73220, 73189, 70404, 72026, 72891, 68988]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 14-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 3/3 `have`s; 6 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d009-goal`: `letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr IsManifold (𝓡∂ (n + 1)) k (TauCeti.ballExterior φ r)`; queries {'mathlib': 'q0037-mathlib', 'current': 'q0038-current', 'base': 'q0039-base'}.
  - `have this (anonymous)` at line 104: proposition `FiniteDimensional ℝ E` searched as `d009-have-104-this-1-prop` with queries {'mathlib': 'q0013-mathlib', 'current': 'q0014-current', 'base': 'q0015-base'}; complete proof term `.of_fact_finrank_eq_succ n` searched as `d009-have-104-this-1-term` with queries {'mathlib': 'q0016-mathlib', 'current': 'q0017-current', 'base': 'q0018-base'}.
  - `have this (anonymous)` at line 105: proposition `IsManifold (𝓡 n) k (S E)` searched as `d009-have-105-this-2-prop` with queries {'mathlib': 'q0040-mathlib', 'current': 'q0041-current', 'base': 'q0042-base'}; complete proof term `IsManifold.of_le le_top` searched as `d009-have-105-this-2-term` with queries {'mathlib': 'q0043-mathlib', 'current': 'q0044-current', 'base': 'q0045-base'}.
  - `have hbd` at line 106, inferred proposition; complete proof term `TauCeti.isLocalDiffeomorph_sphereBicollar (n := n) hφd hk hr.ne'` searched as `d009-have-106-hbd-3-term` with queries {'mathlib': 'q0046-mathlib', 'current': 'q0047-current', 'base': 'q0048-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'k (implicit) : WithTop ℕ∞', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hφd (explicit) : IsLocalDiffeomorph (modelWithCornersSelf ℝ E) (modelWithCornersEuclideanHalfSpace (n + 1)) k φ', 'hk (explicit) : k ≤ ↑⊤', 'hr (explicit) : 0 < r']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X', 'IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) k X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 14 lines (limit 50).

## 10. `contMDiff_subtypeVal_ballExteriorChartedSpaceOfHalfSpace`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:116–130`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} {k : WithTop ℕ∞}
  [IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) k X] (hφ : Topology.IsOpenEmbedding φ),
  ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersEuclideanHalfSpace (n + 1)) k φ →
    ∀ (hr : 0 < r),
      ContMDiff (modelWithCornersEuclideanHalfSpace (n + 1)) (modelWithCornersEuclideanHalfSpace (n + 1)) k Subtype.val
```
Lean binder metadata: 16 total, 9 non-instance, 7 instance.
- Q1 checked — full-Mathlib searches for ['contMDiff_subtypeVal_ballExteriorChartedSpaceOfHalfSpace', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior', 'ContMDiff']; hits and commands are in `reuse-final-local.log` §10. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['contMDiff_subtypeVal_ballExteriorChartedSpaceOfHalfSpace', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior', 'ContMDiff'], plus open-PR queries. Nonzero open-PR hits: {'contMDiff_subtypeVal_ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405], 'ContMDiff': [75307, 75678, 75322, 74476, 70711, 69141, 74116, 73713, 72026, 75650, 74040, 74077, 70404, 70691, 74434, 74160, 69595, 75627, 74157, 72023, 73524, 73226, 73438, 75414, 74324, 73613, 73558, 73431, 75877, 47310, 74663, 38736, 64885, 74037, 70406, 73005, 74573, 55038, 75714, 46346, 64855, 38919, 70405, 71416, 74068, 73306, 74159, 72891, 75391, 69421]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 15-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 3/3 `have`s; 6 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d010-goal`: `letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k (Subtype.val : TauCeti.ballExterior φ r → X)`; queries {'mathlib': 'q0049-mathlib', 'current': 'q0050-current', 'base': 'q0051-base'}.
  - `have this (anonymous)` at line 122: proposition `FiniteDimensional ℝ E` searched as `d010-have-122-this-1-prop` with queries {'mathlib': 'q0013-mathlib', 'current': 'q0014-current', 'base': 'q0015-base'}; complete proof term `.of_fact_finrank_eq_succ n` searched as `d010-have-122-this-1-term` with queries {'mathlib': 'q0016-mathlib', 'current': 'q0017-current', 'base': 'q0018-base'}.
  - `have this (anonymous)` at line 123: proposition `IsManifold (𝓡 n) k (S E)` searched as `d010-have-123-this-2-prop` with queries {'mathlib': 'q0040-mathlib', 'current': 'q0041-current', 'base': 'q0042-base'}; complete proof term `IsManifold.of_le le_top` searched as `d010-have-123-this-2-term` with queries {'mathlib': 'q0043-mathlib', 'current': 'q0044-current', 'base': 'q0045-base'}.
  - `have hbd` at line 124, inferred proposition; complete proof term `TauCeti.contMDiff_sphereBicollar (n := n) (r := r) hφd` searched as `d010-have-124-hbd-3-term` with queries {'mathlib': 'q0052-mathlib', 'current': 'q0053-current', 'base': 'q0054-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'k (implicit) : WithTop ℕ∞', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hφd (explicit) : ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersEuclideanHalfSpace (n + 1)) k φ', 'hr (explicit) : 0 < r']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X', 'IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) k X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 15 lines (limit 50).

## 11. `boundary_ballExteriorChartedSpaceOfHalfSpace`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:134–147`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} (hφ : Topology.IsOpenEmbedding φ)
  (hr : 0 < r),
  ModelWithCorners.boundary ↑(TauCeti.ballExterior φ r) =
    Subtype.val ⁻¹' ((Set.range fun u => φ (r • ↑u)) ∪ ModelWithCorners.boundary X)
```
Lean binder metadata: 13 total, 7 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['boundary_ballExteriorChartedSpaceOfHalfSpace', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior', 'sideChartedSpaceOfCharts']; hits and commands are in `reuse-final-local.log` §11. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['boundary_ballExteriorChartedSpaceOfHalfSpace', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior', 'sideChartedSpaceOfCharts'], plus open-PR queries. Nonzero open-PR hits: {'boundary_ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405], 'sideChartedSpaceOfCharts': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 14-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 1/1 `have`s; 3 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d011-goal`: `letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr (𝓡∂ (n + 1)).boundary (TauCeti.ballExterior φ r) = Subtype.val ⁻¹' (range (fun u : sphere (0 : E) 1 ↦ φ (r • (u : E))) ∪ (𝓡∂ (n + 1)).boundary X)`; queries {'mathlib': 'q0055-mathlib', 'current': 'q0056-current', 'base': 'q0057-base'}.
  - `have this (anonymous)` at line 139: proposition `FiniteDimensional ℝ E` searched as `d011-have-139-this-1-prop` with queries {'mathlib': 'q0013-mathlib', 'current': 'q0014-current', 'base': 'q0015-base'}; complete proof term `.of_fact_finrank_eq_succ n` searched as `d011-have-139-this-1-term` with queries {'mathlib': 'q0016-mathlib', 'current': 'q0017-current', 'base': 'q0018-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 14 lines (limit 50).

## 12. `interior_ballExteriorChartedSpaceOfHalfSpace`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:151–164`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} (hφ : Topology.IsOpenEmbedding φ)
  (hr : 0 < r),
  ModelWithCorners.interior ↑(TauCeti.ballExterior φ r) =
    Subtype.val ⁻¹' ((Set.range fun u => φ (r • ↑u)) ∪ ModelWithCorners.boundary X)ᶜ
```
Lean binder metadata: 13 total, 7 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['interior_ballExteriorChartedSpaceOfHalfSpace', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior', 'sideChartedSpaceOfCharts']; hits and commands are in `reuse-final-local.log` §12. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['interior_ballExteriorChartedSpaceOfHalfSpace', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior', 'sideChartedSpaceOfCharts'], plus open-PR queries. Nonzero open-PR hits: {'interior_ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405], 'sideChartedSpaceOfCharts': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 14-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 1/1 `have`s; 3 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d012-goal`: `letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr (𝓡∂ (n + 1)).interior (TauCeti.ballExterior φ r) = Subtype.val ⁻¹' (range (fun u : sphere (0 : E) 1 ↦ φ (r • (u : E))) ∪ (𝓡∂ (n + 1)).boundary X)ᶜ`; queries {'mathlib': 'q0058-mathlib', 'current': 'q0059-current', 'base': 'q0060-base'}.
  - `have this (anonymous)` at line 156: proposition `FiniteDimensional ℝ E` searched as `d012-have-156-this-1-prop` with queries {'mathlib': 'q0013-mathlib', 'current': 'q0014-current', 'base': 'q0015-base'}; complete proof term `.of_fact_finrank_eq_succ n` searched as `d012-have-156-this-1-term` with queries {'mathlib': 'q0016-mathlib', 'current': 'q0017-current', 'base': 'q0018-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 14 lines (limit 50).

## 13. `mem_exterior_of_mem_boundary`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:169–174`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ},
  Set.range φ ⊆ ModelWithCorners.interior X →
    ∀ {x : X}, x ∈ ModelWithCorners.boundary X → x ∈ Topology.IsOpenEmbedding.C✝ φ r
```
Lean binder metadata: 11 total, 8 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['mem_exterior_of_mem_boundary', 'ballExterior']; hits and commands are in `reuse-final-local.log` §13. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['mem_exterior_of_mem_boundary', 'ballExterior'], plus open-PR queries. Nonzero open-PR hits: {'mem_exterior_of_mem_boundary': [70406], 'ballExterior': [70406, 70405]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 6-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d013-goal`: `x ∈ C φ r`; queries {'mathlib': 'q0061-mathlib', 'current': 'q0062-current', 'base': 'q0063-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφi (explicit) : Set.range φ ⊆ ModelWithCorners.interior X', 'x (implicit) : X', 'hx (explicit) : x ∈ ModelWithCorners.boundary X']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 6 lines (limit 50).

## 14. `mem_exterior_range`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:177–182`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] {φ : E → X} {r : ℝ},
  Topology.IsOpenEmbedding φ →
    0 < r →
      ∀ (u : ↑(Topology.IsOpenEmbedding.S✝ E)), Topology.IsOpenEmbedding.f✝ φ r u ∈ Topology.IsOpenEmbedding.C✝ φ r
```
Lean binder metadata: 10 total, 7 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['mem_exterior_range', 'collarPiece', 'sphereBicollar', 'ballExterior']; hits and commands are in `reuse-final-local.log` §14. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['mem_exterior_range', 'collarPiece', 'sphereBicollar', 'ballExterior'], plus open-PR queries. Nonzero open-PR hits: {'collarPiece': [70406], 'sphereBicollar': [70406, 70405], 'ballExterior': [70406, 70405]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 6-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 1/1 `have`s; 2 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d014-goal`: `f φ r u ∈ C φ r`; queries {'mathlib': 'q0064-mathlib', 'current': 'q0065-current', 'base': 'q0066-base'}.
  - `have h` at line 179, inferred proposition; complete proof term `(IsBicollar.collarPiece (TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr) (u, 0)).property` searched as `d014-have-179-h-1-term` with queries {'mathlib': 'q0067-mathlib', 'current': 'q0068-current', 'base': 'q0069-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r', 'u (explicit) : ↑(Topology.IsOpenEmbedding.S✝ E)']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 6 lines (limit 50).

## 15. `notMem_range_of_mem_boundary`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:185–189`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ},
  Set.range φ ⊆ ModelWithCorners.interior X →
    ∀ {x : X}, x ∈ ModelWithCorners.boundary X → x ∉ Set.range (Topology.IsOpenEmbedding.f✝ φ r)
```
Lean binder metadata: 12 total, 8 non-instance, 4 instance.
- Q1 checked — full-Mathlib searches for ['notMem_range_of_mem_boundary', 'disjoint_interior_boundary']; hits and commands are in `reuse-final-local.log` §15. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['notMem_range_of_mem_boundary', 'disjoint_interior_boundary'], plus open-PR queries. Nonzero open-PR hits: {'notMem_range_of_mem_boundary': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse: not applicable — recomputed declaration span 5 ≤ 5 lines; declaration-specific Q1/Q2 searches above still apply.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφi (explicit) : Set.range φ ⊆ ModelWithCorners.interior X', 'x (implicit) : X', 'hx (explicit) : x ∈ ModelWithCorners.boundary X']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 5 lines (limit 50).

## 16. `mem_boundary_boundaryPoint`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:191–198`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} (hφ : Topology.IsOpenEmbedding φ)
  (hr : 0 < r) (hφi : Set.range φ ⊆ ModelWithCorners.interior X) (x : ↑(ModelWithCorners.boundary X)),
  ⟨↑x, ⋯⟩ ∈ ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r)
```
Lean binder metadata: 15 total, 9 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['mem_boundary_boundaryPoint', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior']; hits and commands are in `reuse-final-local.log` §16. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['mem_boundary_boundaryPoint', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior'], plus open-PR queries. Nonzero open-PR hits: {'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 8-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d016-goal`: `letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr (⟨x.val, mem_exterior_of_mem_boundary hφi x.property⟩ : C φ r) ∈ (𝓡∂ (n + 1)).boundary (C φ r)`; queries {'mathlib': 'q0070-mathlib', 'current': 'q0071-current', 'base': 'q0072-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r', 'hφi (explicit) : Set.range φ ⊆ ModelWithCorners.interior X', 'x (explicit) : ↑(ModelWithCorners.boundary X)']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 8 lines (limit 50).

## 17. `mem_boundary_rangePoint`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:200–206`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} (hφ : Topology.IsOpenEmbedding φ)
  (hr : 0 < r) (u : ↑(Topology.IsOpenEmbedding.S✝ E)),
  ⟨Topology.IsOpenEmbedding.f✝ φ r u, ⋯⟩ ∈ ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r)
```
Lean binder metadata: 14 total, 8 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['mem_boundary_rangePoint', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior']; hits and commands are in `reuse-final-local.log` §17. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['mem_boundary_rangePoint', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior'], plus open-PR queries. Nonzero open-PR hits: {'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 7-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d017-goal`: `letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr (⟨f φ r u, mem_exterior_range hφ hr u⟩ : C φ r) ∈ (𝓡∂ (n + 1)).boundary (C φ r)`; queries {'mathlib': 'q0073-mathlib', 'current': 'q0074-current', 'base': 'q0075-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r', 'u (explicit) : ↑(Topology.IsOpenEmbedding.S✝ E)']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 7 lines (limit 50).

## 18. `boundaryPoint`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:208–215`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
{E : Type u_1} →
  {X : Type u_2} →
    {n : ℕ} →
      [inst : NormedAddCommGroup E] →
        [inst_1 : TopologicalSpace X] →
          [inst_2 : InnerProductSpace ℝ E] →
            [inst_3 : Fact (Module.finrank ℝ E = n + 1)] →
              [inst_4 : T2Space X] →
                [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] →
                  {φ : E → X} →
                    {r : ℝ} →
                      (hφ : Topology.IsOpenEmbedding φ) →
                        (hr : 0 < r) →
                          Set.range φ ⊆ ModelWithCorners.interior X →
                            ↑(ModelWithCorners.boundary X) →
                              ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r))
```
Lean binder metadata: 15 total, 9 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['boundaryPoint', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior']; hits and commands are in `reuse-final-local.log` §18. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['boundaryPoint', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior'], plus open-PR queries. Nonzero open-PR hits: {'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 8-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d018-goal`: `letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr (𝓡∂ (n + 1)).boundary (C φ r)`; queries {'mathlib': 'q0076-mathlib', 'current': 'q0077-current', 'base': 'q0078-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r', 'hφi (explicit) : Set.range φ ⊆ ModelWithCorners.interior X', 'x (explicit) : ↑(ModelWithCorners.boundary X)']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 8 lines (limit 50).

## 19. `rangePoint`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:217–221`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
{E : Type u_1} →
  {X : Type u_2} →
    {n : ℕ} →
      [inst : NormedAddCommGroup E] →
        [inst_1 : TopologicalSpace X] →
          [inst_2 : InnerProductSpace ℝ E] →
            [inst_3 : Fact (Module.finrank ℝ E = n + 1)] →
              [inst_4 : T2Space X] →
                [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] →
                  {φ : E → X} →
                    {r : ℝ} →
                      (hφ : Topology.IsOpenEmbedding φ) →
                        (hr : 0 < r) →
                          ↑(Topology.IsOpenEmbedding.S✝ E) →
                            ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r))
```
Lean binder metadata: 14 total, 8 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['rangePoint', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior']; hits and commands are in `reuse-final-local.log` §19. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['rangePoint', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior'], plus open-PR queries. Nonzero open-PR hits: {'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse: not applicable — recomputed declaration span 5 ≤ 5 lines; declaration-specific Q1/Q2 searches above still apply.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r', 'u (explicit) : ↑(Topology.IsOpenEmbedding.S✝ E)']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 5 lines (limit 50).

## 20. `boundary_of_notMem_range`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:223–232`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} (hφ : Topology.IsOpenEmbedding φ)
  (hr : 0 < r) (q : ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r))),
  ↑↑q ∉ Set.range (Topology.IsOpenEmbedding.f✝ φ r) → ↑↑q ∈ ModelWithCorners.boundary X
```
Lean binder metadata: 15 total, 9 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['boundary_of_notMem_range', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior']; hits and commands are in `reuse-final-local.log` §20. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['boundary_of_notMem_range', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior'], plus open-PR queries. Nonzero open-PR hits: {'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 10-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 1/1 `have`s; 3 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d020-goal`: `(q.val.val : X) ∈ (𝓡∂ (n + 1)).boundary X`; queries {'mathlib': 'q0079-mathlib', 'current': 'q0080-current', 'base': 'q0081-base'}.
  - `have hb` at line 229: proposition `q.val ∈ Subtype.val ⁻¹' (range (f φ r) ∪ (𝓡∂ (n + 1)).boundary X)` searched as `d020-have-229-hb-1-prop` with queries {'mathlib': 'q0082-mathlib', 'current': 'q0083-current', 'base': 'q0084-base'}; complete proof term `by rw [← boundary_ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr] exact q.property` searched as `d020-have-229-hb-1-term` with queries {'mathlib': 'q0085-mathlib', 'current': 'q0086-current', 'base': 'q0087-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r', 'q (explicit) : ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r))', 'hq (explicit) : ↑↑q ∉ Set.range (Topology.IsOpenEmbedding.f✝ φ r)']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 10 lines (limit 50).

## 21. `injective_range`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:235–237`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] {φ : E → X} {r : ℝ},
  Topology.IsOpenEmbedding φ → 0 < r → Function.Injective (Topology.IsOpenEmbedding.f✝ φ r)
```
Lean binder metadata: 9 total, 6 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['injective_range', 'smul_right_injective']; hits and commands are in `reuse-final-local.log` §21. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['injective_range', 'smul_right_injective'], plus open-PR queries. Nonzero open-PR hits: {'smul_right_injective': [73050, 61416, 70222, 58864]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse: not applicable — recomputed declaration span 3 ≤ 5 lines; declaration-specific Q1/Q2 searches above still apply.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 3 lines (limit 50).

## 22. `boundarySumHomeomorph`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:239–271`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
{E : Type u_1} →
  {X : Type u_2} →
    {n : ℕ} →
      [inst : NormedAddCommGroup E] →
        [inst_1 : TopologicalSpace X] →
          [inst_2 : InnerProductSpace ℝ E] →
            [inst_3 : Fact (Module.finrank ℝ E = n + 1)] →
              [inst_4 : T2Space X] →
                [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] →
                  {φ : E → X} →
                    {r : ℝ} →
                      (hφ : Topology.IsOpenEmbedding φ) →
                        (hr : 0 < r) →
                          Set.range φ ⊆ ModelWithCorners.interior X →
                            ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r)) ≃ₜ
                              ↑(ModelWithCorners.boundary X) ⊕ ↑(Topology.IsOpenEmbedding.S✝ E)
```
Lean binder metadata: 14 total, 8 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['boundarySumHomeomorph', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior']; hits and commands are in `reuse-final-local.log` §22. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['boundarySumHomeomorph', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior'], plus open-PR queries. Nonzero open-PR hits: {'boundarySumHomeomorph': [70406], 'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 33-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 9/9 `have`s; 19 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d022-goal`: `letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr (𝓡∂ (n + 1)).boundary (C φ r) ≃ₜ ((𝓡∂ (n + 1)).boundary X ⊕ S E)`; queries {'mathlib': 'q0088-mathlib', 'current': 'q0089-current', 'base': 'q0090-base'}.
  - `have this (anonymous)` at line 244: proposition `FiniteDimensional ℝ E` searched as `d022-have-244-this-1-prop` with queries {'mathlib': 'q0013-mathlib', 'current': 'q0014-current', 'base': 'q0015-base'}; complete proof term `.of_fact_finrank_eq_succ n` searched as `d022-have-244-this-1-term` with queries {'mathlib': 'q0016-mathlib', 'current': 'q0017-current', 'base': 'q0018-base'}.
  - `have hg` at line 245: proposition `IsClosedEmbedding fun q : (𝓡∂ (n + 1)).boundary (C φ r) ↦ q.val.val` searched as `d022-have-245-hg-2-prop` with queries {'mathlib': 'q0091-mathlib', 'current': 'q0092-current', 'base': 'q0093-base'}; complete proof term `hφ.isClosed_ballExterior.isClosedEmbedding_subtypeVal.comp ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional (C φ r)).isClosedEmbedding_subtypeVal` searched as `d022-have-245-hg-2-term` with queries {'mathlib': 'q0094-mathlib', 'current': 'q0095-current', 'base': 'q0096-base'}.
  - `have hia` at line 249: proposition `IsClosedEmbedding (boundaryPoint (n := n) hφ hr hφi)` searched as `d022-have-249-hia-3-prop` with queries {'mathlib': 'q0097-mathlib', 'current': 'q0098-current', 'base': 'q0099-base'}; complete proof term `(IsClosedEmbedding.of_comp_iff hg).1 ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional X).isClosedEmbedding_subtypeVal` searched as `d022-have-249-hia-3-term` with queries {'mathlib': 'q0100-mathlib', 'current': 'q0101-current', 'base': 'q0102-base'}.
  - `have hfc` at line 252: proposition `Continuous (f φ r)` searched as `d022-have-252-hfc-4-prop` with queries {'mathlib': 'q0103-mathlib', 'current': 'q0104-current', 'base': 'q0105-base'}; complete proof term `hφ.continuous.comp (by fun_prop)` searched as `d022-have-252-hfc-4-term` with queries {'mathlib': 'q0106-mathlib', 'current': 'q0107-current', 'base': 'q0108-base'}.
  - `have hfe` at line 253: proposition `IsClosedEmbedding (f φ r)` searched as `d022-have-253-hfe-5-prop` with queries {'mathlib': 'q0109-mathlib', 'current': 'q0110-current', 'base': 'q0111-base'}; complete proof term `hfc.isClosedEmbedding (injective_range hφ hr)` searched as `d022-have-253-hfe-5-term` with queries {'mathlib': 'q0112-mathlib', 'current': 'q0113-current', 'base': 'q0114-base'}.
  - `have hir` at line 254: proposition `IsClosedEmbedding (rangePoint (n := n) hφ hr)` searched as `d022-have-254-hir-6-prop` with queries {'mathlib': 'q0115-mathlib', 'current': 'q0116-current', 'base': 'q0117-base'}; complete proof term `(IsClosedEmbedding.of_comp_iff hg).1 hfe` searched as `d022-have-254-hir-6-term` with queries {'mathlib': 'q0118-mathlib', 'current': 'q0119-current', 'base': 'q0120-base'}.
  - `have hinj` at line 256: proposition `Function.Injective (Sum.elim (boundaryPoint (n := n) hφ hr hφi) (rangePoint (n := n) hφ hr))` searched as `d022-have-256-hinj-7-prop` with queries {'mathlib': 'q0121-mathlib', 'current': 'q0122-current', 'base': 'q0123-base'}; complete proof term `by rw [Sum.elim_injective] refine ⟨hia.injective, hir.injective, fun x u h ↦ ?_⟩ exact notMem_range_of_mem_boundary hφi x.property ⟨u, (congrArg (fun q ↦ q.val.val) h).symm⟩` searched as `d022-have-256-hinj-7-term` with queries {'mathlib': 'q0124-mathlib', 'current': 'q0125-current', 'base': 'q0126-base'}.
  - `have hsurj` at line 262: proposition `Function.Surjective (Sum.elim (boundaryPoint (n := n) hφ hr hφi) (rangePoint (n := n) hφ hr))` searched as `d022-have-262-hsurj-8-prop` with queries {'mathlib': 'q0127-mathlib', 'current': 'q0128-current', 'base': 'q0129-base'}; complete proof term `by intro q have hb : q.val ∈ Subtype.val ⁻¹' (range (f φ r) ∪ (𝓡∂ (n + 1)).boundary X) := by rw [← boundary_ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr] exact q.property rcases hb with ⟨u, hu⟩ | hb · exact ⟨.inr u, Subtype.ext (Subtype.ext hu)⟩ · exact ⟨.inl ⟨q.val.val, hb⟩, Subtype.ext (Subtype.ext rfl)⟩` searched as `d022-have-262-hsurj-8-term` with queries {'mathlib': 'q0130-mathlib', 'current': 'q0131-current', 'base': 'q0132-base'}.
  - `have hb` at line 265: proposition `q.val ∈ Subtype.val ⁻¹' (range (f φ r) ∪ (𝓡∂ (n + 1)).boundary X)` searched as `d022-have-265-hb-9-prop` with queries {'mathlib': 'q0082-mathlib', 'current': 'q0083-current', 'base': 'q0084-base'}; complete proof term `by rw [← boundary_ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr] exact q.property` searched as `d022-have-265-hb-9-term` with queries {'mathlib': 'q0085-mathlib', 'current': 'q0086-current', 'base': 'q0087-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r', 'hφi (explicit) : Set.range φ ⊆ ModelWithCorners.interior X']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 33 lines (limit 50).

## 23. `boundarySumHomeomorph_symm_apply_inl`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:273–278`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} (hφ : Topology.IsOpenEmbedding φ)
  (hr : 0 < r) (hφi : Set.range φ ⊆ ModelWithCorners.interior X) (x : ↑(ModelWithCorners.boundary X)),
  (Topology.IsOpenEmbedding.boundarySumHomeomorph✝ hφ hr hφi).symm (Sum.inl x) =
    Topology.IsOpenEmbedding.boundaryPoint✝ hφ hr hφi x
```
Lean binder metadata: 15 total, 9 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['boundarySumHomeomorph_symm_apply_inl', 'boundarySumHomeomorph', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior']; hits and commands are in `reuse-final-local.log` §23. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['boundarySumHomeomorph_symm_apply_inl', 'boundarySumHomeomorph', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior'], plus open-PR queries. Nonzero open-PR hits: {'boundarySumHomeomorph': [70406], 'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 6-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d023-goal`: `letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr (boundarySumHomeomorph hφ hr hφi).symm (.inl x) = boundaryPoint (n := n) hφ hr hφi x`; queries {'mathlib': 'q0133-mathlib', 'current': 'q0134-current', 'base': 'q0135-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r', 'hφi (explicit) : Set.range φ ⊆ ModelWithCorners.interior X', 'x (explicit) : ↑(ModelWithCorners.boundary X)']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 6 lines (limit 50).

## 24. `boundarySumHomeomorph_symm_apply_inr`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:280–284`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} (hφ : Topology.IsOpenEmbedding φ)
  (hr : 0 < r) (hφi : Set.range φ ⊆ ModelWithCorners.interior X) (u : ↑(Topology.IsOpenEmbedding.S✝ E)),
  (Topology.IsOpenEmbedding.boundarySumHomeomorph✝ hφ hr hφi).symm (Sum.inr u) =
    Topology.IsOpenEmbedding.rangePoint✝ hφ hr u
```
Lean binder metadata: 15 total, 9 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['boundarySumHomeomorph_symm_apply_inr', 'boundarySumHomeomorph', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior']; hits and commands are in `reuse-final-local.log` §24. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['boundarySumHomeomorph_symm_apply_inr', 'boundarySumHomeomorph', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior'], plus open-PR queries. Nonzero open-PR hits: {'boundarySumHomeomorph': [70406], 'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse: not applicable — recomputed declaration span 5 ≤ 5 lines; declaration-specific Q1/Q2 searches above still apply.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r', 'hφi (explicit) : Set.range φ ⊆ ModelWithCorners.interior X', 'u (explicit) : ↑(Topology.IsOpenEmbedding.S✝ E)']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 5 lines (limit 50).

## 25. `boundarySumHomeomorph_apply_of_mem_range`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:290–299`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} (hφ : Topology.IsOpenEmbedding φ)
  (hr : 0 < r) (hφi : Set.range φ ⊆ ModelWithCorners.interior X)
  (q : ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r)))
  (hq : ↑↑q ∈ Set.range (Topology.IsOpenEmbedding.f✝ φ r)),
  (Topology.IsOpenEmbedding.boundarySumHomeomorph✝ hφ hr hφi) q = Sum.inr (Exists.choose hq)
```
Lean binder metadata: 16 total, 10 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['boundarySumHomeomorph_apply_of_mem_range', 'boundarySumHomeomorph', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior']; hits and commands are in `reuse-final-local.log` §25. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['boundarySumHomeomorph_apply_of_mem_range', 'boundarySumHomeomorph', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior'], plus open-PR queries. Nonzero open-PR hits: {'boundarySumHomeomorph': [70406], 'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 10-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d025-goal`: `boundarySumHomeomorph hφ hr hφi q = .inr hq.choose`; queries {'mathlib': 'q0136-mathlib', 'current': 'q0137-current', 'base': 'q0138-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r', 'hφi (explicit) : Set.range φ ⊆ ModelWithCorners.interior X', 'q (explicit) : ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r))', 'hq (explicit) : ↑↑q ∈ Set.range (Topology.IsOpenEmbedding.f✝ φ r)']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 10 lines (limit 50).

## 26. `boundarySumHomeomorph_apply_of_notMem_range`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:301–311`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} (hφ : Topology.IsOpenEmbedding φ)
  (hr : 0 < r) (hφi : Set.range φ ⊆ ModelWithCorners.interior X)
  (q : ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r)))
  (hq : ↑↑q ∉ Set.range (Topology.IsOpenEmbedding.f✝ φ r)),
  (Topology.IsOpenEmbedding.boundarySumHomeomorph✝ hφ hr hφi) q = Sum.inl ⟨↑↑q, ⋯⟩
```
Lean binder metadata: 16 total, 10 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['boundarySumHomeomorph_apply_of_notMem_range', 'boundarySumHomeomorph', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior']; hits and commands are in `reuse-final-local.log` §26. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['boundarySumHomeomorph_apply_of_notMem_range', 'boundarySumHomeomorph', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior'], plus open-PR queries. Nonzero open-PR hits: {'boundarySumHomeomorph': [70406], 'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 11-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d026-goal`: `boundarySumHomeomorph hφ hr hφi q = .inl ⟨q.val.val, boundary_of_notMem_range hφ hr q hq⟩`; queries {'mathlib': 'q0139-mathlib', 'current': 'q0140-current', 'base': 'q0141-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r', 'hφi (explicit) : Set.range φ ⊆ ModelWithCorners.interior X', 'q (explicit) : ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r))', 'hq (explicit) : ↑↑q ∉ Set.range (Topology.IsOpenEmbedding.f✝ φ r)']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 11 lines (limit 50).

## 27. `range_normal_eq_zero`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:313–331`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} (hφ : Topology.IsOpenEmbedding φ)
  (hr : 0 < r) (q : ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r)))
  (u : ↑(Topology.IsOpenEmbedding.S✝ E)) (v : ↑(Topology.IsOpenEmbedding.S✝ E) × EuclideanHalfSpace 1),
  TauCeti.IsBicollar.collarPiece ⋯ v = ↑q → ↑q ∈ (TauCeti.IsBicollar.collarChart ⋯ ⋯ u).source → v.2 = 0
```
Lean binder metadata: 18 total, 12 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['range_normal_eq_zero', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior']; hits and commands are in `reuse-final-local.log` §27. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['range_normal_eq_zero', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior'], plus open-PR queries. Nonzero open-PR hits: {'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 19-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 1/1 `have`s; 2 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d027-goal`: `v.2 = 0`; queries {'mathlib': 'q0142-mathlib', 'current': 'q0143-current', 'base': 'q0144-base'}.
  - `have hz` at line 323, inferred proposition; complete proof term `(ModelWithCorners.mem_boundary_euclideanHalfSpace_iff (e := IsBicollar.collarChart (n := n) (TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr) (hφ.isBicollar_sphereBicollar hr) u) (x := q.val) hu).1 q.property` searched as `d027-have-323-hz-1-term` with queries {'mathlib': 'q0145-mathlib', 'current': 'q0146-current', 'base': 'q0147-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r', 'q (explicit) : ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r))', 'u (explicit) : ↑(Topology.IsOpenEmbedding.S✝ E)', 'v (explicit) : ↑(Topology.IsOpenEmbedding.S✝ E) × EuclideanHalfSpace 1', 'hv (explicit) : TauCeti.IsBicollar.collarPiece ⋯ v = ↑q', 'hu (explicit) : ↑q ∈ (TauCeti.IsBicollar.collarChart ⋯ ⋯ u).source']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 19 lines (limit 50).

## 28. `chartAt_homeomorph_of_mem_range_of_collarPiece`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:333–379`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} (hφ : Topology.IsOpenEmbedding φ)
  (hr : 0 < r) (hφi : Set.range φ ⊆ ModelWithCorners.interior X)
  (p q : ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r)))
  (hp : ↑↑p ∈ Set.range (Topology.IsOpenEmbedding.f✝ φ r))
  (v : ↑(Topology.IsOpenEmbedding.S✝ E) × EuclideanHalfSpace 1),
  TauCeti.IsBicollar.collarPiece ⋯ v = ↑q →
    ↑q ∈ (TauCeti.IsBicollar.collarChart ⋯ ⋯ (Exists.choose hp)).source →
      chartAt (EuclideanHalfSpace (n + 1)) ↑p = TauCeti.IsBicollar.collarChart ⋯ ⋯ (Exists.choose hp) →
        ↑(chartAt (EuclideanSpace ℝ (Fin n)) ((Topology.IsOpenEmbedding.boundarySumHomeomorph✝ hφ hr hφi) p))
            ((Topology.IsOpenEmbedding.boundarySumHomeomorph✝ hφ hr hφi) q) =
          ↑(chartAt (EuclideanSpace ℝ (Fin n)) p) q
```
Lean binder metadata: 21 total, 15 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['chartAt_homeomorph_of_mem_range_of_collarPiece', 'chartAt_homeomorph', 'collarPiece', 'ballExteriorChartedSpaceOfHalfSpace']; hits and commands are in `reuse-final-local.log` §28. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['chartAt_homeomorph_of_mem_range_of_collarPiece', 'chartAt_homeomorph', 'collarPiece', 'ballExteriorChartedSpaceOfHalfSpace'], plus open-PR queries. Nonzero open-PR hits: {'collarPiece': [70406], 'ballExteriorChartedSpaceOfHalfSpace': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 47-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 7/7 `have`s; 14 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d028-goal`: `chartAt (EuclideanSpace ℝ (Fin n)) (boundarySumHomeomorph hφ hr hφi p) (boundarySumHomeomorph hφ hr hφi q) = chartAt (EuclideanSpace ℝ (Fin n)) p q`; queries {'mathlib': 'q0148-mathlib', 'current': 'q0149-current', 'base': 'q0150-base'}.
  - `have hv0` at line 349, inferred proposition; complete proof term `range_normal_eq_zero hφ hr q hp.choose v hv hq` searched as `d028-have-349-hv0-1-term` with queries {'mathlib': 'q0151-mathlib', 'current': 'q0152-current', 'base': 'q0153-base'}.
  - `have hqv` at line 350: proposition `f φ r v.1 = q.val.val` searched as `d028-have-350-hqv-2-prop` with queries {'mathlib': 'q0154-mathlib', 'current': 'q0155-current', 'base': 'q0156-base'}; complete proof term `by rw [← hv, show v = (v.1, 0) from Prod.ext rfl hv0, IsBicollar.collarPiece_apply_zero (hφ.isBicollar_sphereBicollar hr) (TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr)]` searched as `d028-have-350-hqv-2-term` with queries {'mathlib': 'q0157-mathlib', 'current': 'q0158-current', 'base': 'q0159-base'}.
  - `have hqr` at line 354: proposition `(q.val.val : X) ∈ range (f φ r)` searched as `d028-have-354-hqr-3-prop` with queries {'mathlib': 'q0160-mathlib', 'current': 'q0161-current', 'base': 'q0162-base'}; complete proof term `⟨v.1, hqv⟩` searched as `d028-have-354-hqr-3-term` with queries {'mathlib': 'q0163-mathlib', 'current': 'q0164-current', 'base': 'q0165-base'}.
  - `have hformula` at line 355: proposition `IsBicollar.collarChart (n := n) (TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr) (hφ.isBicollar_sphereBicollar hr) hp.choose q.val = EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n (chartAt (EuclideanSpace ℝ (Fin n)) hp.choose v.1, v.2)` searched as `d028-have-355-hformula-4-prop` with queries {'mathlib': 'q0166-mathlib', 'current': 'q0167-current', 'base': 'q0168-base'}; complete proof term `by rw [← hv, IsBicollar.collarChart_apply_collarPiece]` searched as `d028-have-355-hformula-4-term` with queries {'mathlib': 'q0169-mathlib', 'current': 'q0170-current', 'base': 'q0171-base'}.
  - `have hvc` at line 361: proposition `v.1 = hqr.choose` searched as `d028-have-361-hvc-5-prop` with queries {'mathlib': 'q0172-mathlib', 'current': 'q0173-current', 'base': 'q0174-base'}; complete proof term `injective_range hφ hr (hqv.trans hqr.choose_spec.symm)` searched as `d028-have-361-hvc-5-term` with queries {'mathlib': 'q0175-mathlib', 'current': 'q0176-current', 'base': 'q0177-base'}.
  - `have hpmap` at line 362: proposition `boundarySumHomeomorph hφ hr hφi p = .inr hp.choose` searched as `d028-have-362-hpmap-6-prop` with queries {'mathlib': 'q0178-mathlib', 'current': 'q0179-current', 'base': 'q0180-base'}; complete proof term `boundarySumHomeomorph_apply_of_mem_range hφ hr hφi p hp` searched as `d028-have-362-hpmap-6-term` with queries {'mathlib': 'q0181-mathlib', 'current': 'q0182-current', 'base': 'q0183-base'}.
  - `have hqmap` at line 364: proposition `boundarySumHomeomorph hφ hr hφi q = .inr hqr.choose` searched as `d028-have-364-hqmap-7-prop` with queries {'mathlib': 'q0184-mathlib', 'current': 'q0185-current', 'base': 'q0186-base'}; complete proof term `boundarySumHomeomorph_apply_of_mem_range hφ hr hφi q hqr` searched as `d028-have-364-hqmap-7-term` with queries {'mathlib': 'q0187-mathlib', 'current': 'q0188-current', 'base': 'q0189-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r', 'hφi (explicit) : Set.range φ ⊆ ModelWithCorners.interior X', 'p (explicit) : ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r))', 'q (explicit) : ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r))', 'hp (explicit) : ↑↑p ∈ Set.range (Topology.IsOpenEmbedding.f✝ φ r)', 'v (explicit) : ↑(Topology.IsOpenEmbedding.S✝ E) × EuclideanHalfSpace 1', 'hv (explicit) : TauCeti.IsBicollar.collarPiece ⋯ v = ↑q', 'hq (explicit) : ↑q ∈ (TauCeti.IsBicollar.collarChart ⋯ ⋯ (Exists.choose hp)).source', 'hpr (explicit) : chartAt (EuclideanHalfSpace (n + 1)) ↑p = TauCeti.IsBicollar.collarChart ⋯ ⋯ (Exists.choose hp)']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 47 lines (limit 50).

## 29. `chartAt_homeomorph_of_mem_range`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:381–410`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} (hφ : Topology.IsOpenEmbedding φ)
  (hr : 0 < r) (hφi : Set.range φ ⊆ ModelWithCorners.interior X)
  (p q : ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r))),
  ↑↑p ∈ Set.range (Topology.IsOpenEmbedding.f✝ φ r) →
    q ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source →
      ↑(chartAt (EuclideanSpace ℝ (Fin n)) ((Topology.IsOpenEmbedding.boundarySumHomeomorph✝ hφ hr hφi) p))
          ((Topology.IsOpenEmbedding.boundarySumHomeomorph✝ hφ hr hφi) q) =
        ↑(chartAt (EuclideanSpace ℝ (Fin n)) p) q
```
Lean binder metadata: 18 total, 12 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['chartAt_homeomorph_of_mem_range', 'chartAt_homeomorph', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior']; hits and commands are in `reuse-final-local.log` §29. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['chartAt_homeomorph_of_mem_range', 'chartAt_homeomorph', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior'], plus open-PR queries. Nonzero open-PR hits: {'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 30-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 2/2 `have`s; 5 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d029-goal`: `chartAt (EuclideanSpace ℝ (Fin n)) (boundarySumHomeomorph hφ hr hφi p) (boundarySumHomeomorph hφ hr hφi q) = chartAt (EuclideanSpace ℝ (Fin n)) p q`; queries {'mathlib': 'q0148-mathlib', 'current': 'q0149-current', 'base': 'q0150-base'}.
  - `have hpr` at line 391: proposition `chartAt (EuclideanHalfSpace (n + 1)) p.val = IsBicollar.collarChart (n := n) (TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr) (hφ.isBicollar_sphereBicollar hr) hp.choose` searched as `d029-have-391-hpr-1-prop` with queries {'mathlib': 'q0190-mathlib', 'current': 'q0191-current', 'base': 'q0192-base'}; complete proof term `by rw [ballExteriorChartedSpaceOfHalfSpace_chartAt, dite_eq_left hp]` searched as `d029-have-391-hpr-1-term` with queries {'mathlib': 'q0193-mathlib', 'current': 'q0194-current', 'base': 'q0195-base'}.
  - `have hv` at line 404: proposition `IsBicollar.collarPiece (TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr) v = q.val` searched as `d029-have-404-hv-2-prop` with queries {'mathlib': 'q0196-mathlib', 'current': 'q0197-current', 'base': 'q0198-base'}; complete proof term `by rw [← IsBicollar.collarChart_symm_apply] exact (IsBicollar.collarChart (n := n) (TauCeti.preimage_sphereBicollar_ballExterior hφ.injective hr) (hφ.isBicollar_sphereBicollar hr) hp.choose).left_inv hq` searched as `d029-have-404-hv-2-term` with queries {'mathlib': 'q0199-mathlib', 'current': 'q0200-current', 'base': 'q0201-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r', 'hφi (explicit) : Set.range φ ⊆ ModelWithCorners.interior X', 'p (explicit) : ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r))', 'q (explicit) : ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r))', 'hp (explicit) : ↑↑p ∈ Set.range (Topology.IsOpenEmbedding.f✝ φ r)', 'hq (explicit) : q ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 30 lines (limit 50).

## 30. `chartAt_homeomorph_of_notMem_range`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:412–454`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} (hφ : Topology.IsOpenEmbedding φ)
  (hr : 0 < r) (hφi : Set.range φ ⊆ ModelWithCorners.interior X)
  (p q : ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r))),
  ↑↑p ∉ Set.range (Topology.IsOpenEmbedding.f✝ φ r) →
    q ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source →
      ↑(chartAt (EuclideanSpace ℝ (Fin n)) ((Topology.IsOpenEmbedding.boundarySumHomeomorph✝ hφ hr hφi) p))
          ((Topology.IsOpenEmbedding.boundarySumHomeomorph✝ hφ hr hφi) q) =
        ↑(chartAt (EuclideanSpace ℝ (Fin n)) p) q
```
Lean binder metadata: 18 total, 12 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['chartAt_homeomorph_of_notMem_range', 'chartAt_homeomorph', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior']; hits and commands are in `reuse-final-local.log` §30. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['chartAt_homeomorph_of_notMem_range', 'chartAt_homeomorph', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior'], plus open-PR queries. Nonzero open-PR hits: {'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 43-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 5/5 `have`s; 10 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d030-goal`: `chartAt (EuclideanSpace ℝ (Fin n)) (boundarySumHomeomorph hφ hr hφi p) (boundarySumHomeomorph hφ hr hφi q) = chartAt (EuclideanSpace ℝ (Fin n)) p q`; queries {'mathlib': 'q0148-mathlib', 'current': 'q0149-current', 'base': 'q0150-base'}.
  - `have this (anonymous)` at line 422: proposition `FiniteDimensional ℝ E` searched as `d030-have-422-this-1-prop` with queries {'mathlib': 'q0013-mathlib', 'current': 'q0014-current', 'base': 'q0015-base'}; complete proof term `.of_fact_finrank_eq_succ n` searched as `d030-have-422-this-1-term` with queries {'mathlib': 'q0016-mathlib', 'current': 'q0017-current', 'base': 'q0018-base'}.
  - `have hpr` at line 423: proposition `chartAt (EuclideanHalfSpace (n + 1)) p.val = IsBicollar.offRangeChart (n := n) (hφ.isOpen_ballExterior_sdiff_range hr) p.val hp (chartAt (EuclideanHalfSpace (n + 1)) (p.val.val : X))` searched as `d030-have-423-hpr-2-prop` with queries {'mathlib': 'q0202-mathlib', 'current': 'q0203-current', 'base': 'q0204-base'}; complete proof term `by rw [ballExteriorChartedSpaceOfHalfSpace_chartAt, dite_eq_right hp]` searched as `d030-have-423-hpr-2-term` with queries {'mathlib': 'q0205-mathlib', 'current': 'q0206-current', 'base': 'q0207-base'}.
  - `have hqr` at line 428, inferred proposition; complete proof term `((IsBicollar.mem_offRangeChart_source_iff (hφ.isOpen_ballExterior_sdiff_range hr) p.val hp (chartAt (EuclideanHalfSpace (n + 1)) (p.val.val : X))).1 hq).1` searched as `d030-have-428-hqr-3-term` with queries {'mathlib': 'q0208-mathlib', 'current': 'q0209-current', 'base': 'q0210-base'}.
  - `have hpmap` at line 431: proposition `boundarySumHomeomorph hφ hr hφi p = .inl ⟨p.val.val, boundary_of_notMem_range hφ hr p hp⟩` searched as `d030-have-431-hpmap-4-prop` with queries {'mathlib': 'q0211-mathlib', 'current': 'q0212-current', 'base': 'q0213-base'}; complete proof term `boundarySumHomeomorph_apply_of_notMem_range hφ hr hφi p hp` searched as `d030-have-431-hpmap-4-term` with queries {'mathlib': 'q0214-mathlib', 'current': 'q0215-current', 'base': 'q0216-base'}.
  - `have hqmap` at line 434: proposition `boundarySumHomeomorph hφ hr hφi q = .inl ⟨q.val.val, boundary_of_notMem_range hφ hr q hqr⟩` searched as `d030-have-434-hqmap-5-prop` with queries {'mathlib': 'q0217-mathlib', 'current': 'q0218-current', 'base': 'q0219-base'}; complete proof term `boundarySumHomeomorph_apply_of_notMem_range hφ hr hφi q hqr` searched as `d030-have-434-hqmap-5-term` with queries {'mathlib': 'q0220-mathlib', 'current': 'q0221-current', 'base': 'q0222-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r', 'hφi (explicit) : Set.range φ ⊆ ModelWithCorners.interior X', 'p (explicit) : ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r))', 'q (explicit) : ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r))', 'hp (explicit) : ↑↑p ∉ Set.range (Topology.IsOpenEmbedding.f✝ φ r)', 'hq (explicit) : q ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 43 lines (limit 50).

## 31. `eventually_chartAt_homeomorph`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:456–467`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} (hφ : Topology.IsOpenEmbedding φ)
  (hr : 0 < r) (hφi : Set.range φ ⊆ ModelWithCorners.interior X)
  (p : ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r))),
  ∀ᶠ (q : ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r))) in nhds p,
    ↑(chartAt (EuclideanSpace ℝ (Fin n)) ((Topology.IsOpenEmbedding.boundarySumHomeomorph✝ hφ hr hφi) p))
        ((Topology.IsOpenEmbedding.boundarySumHomeomorph✝ hφ hr hφi) q) =
      ↑(chartAt (EuclideanSpace ℝ (Fin n)) p) q
```
Lean binder metadata: 15 total, 9 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['eventually_chartAt_homeomorph', 'chartAt_homeomorph', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior']; hits and commands are in `reuse-final-local.log` §31. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['eventually_chartAt_homeomorph', 'chartAt_homeomorph', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior'], plus open-PR queries. Nonzero open-PR hits: {'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 12-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d031-goal`: `∀ᶠ q in 𝓝 p, chartAt (EuclideanSpace ℝ (Fin n)) (boundarySumHomeomorph hφ hr hφi p) (boundarySumHomeomorph hφ hr hφi q) = chartAt (EuclideanSpace ℝ (Fin n)) p q`; queries {'mathlib': 'q0223-mathlib', 'current': 'q0224-current', 'base': 'q0225-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r', 'hφi (explicit) : Set.range φ ⊆ ModelWithCorners.interior X', 'p (explicit) : ↑(ModelWithCorners.boundary ↑(Topology.IsOpenEmbedding.C✝ φ r))']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 12 lines (limit 50).

## 32. `boundaryBallExteriorDiffeomorphSum`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:475–487`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
{E : Type u_1} →
  {X : Type u_2} →
    {n : ℕ} →
      [inst : NormedAddCommGroup E] →
        [inst_1 : TopologicalSpace X] →
          [inst_2 : InnerProductSpace ℝ E] →
            [inst_3 : Fact (Module.finrank ℝ E = n + 1)] →
              [inst_4 : T2Space X] →
                [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] →
                  {φ : E → X} →
                    {r : ℝ} →
                      {k : WithTop ℕ∞} →
                        [IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) k X] →
                          (hφ : Topology.IsOpenEmbedding φ) →
                            IsLocalDiffeomorph (modelWithCornersSelf ℝ E) (modelWithCornersEuclideanHalfSpace (n + 1)) k
                                φ →
                              k ≤ ↑⊤ →
                                (hr : 0 < r) →
                                  k ≠ 0 →
                                    Diffeomorph (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
                                      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
                                      (↑(ModelWithCorners.boundary ↑(TauCeti.ballExterior φ r)))
                                      (↑(ModelWithCorners.boundary X) ⊕ ↑(Metric.sphere 0 1)) k
```
Lean binder metadata: 18 total, 11 non-instance, 7 instance.
- Q1 checked — full-Mathlib searches for ['boundaryBallExteriorDiffeomorphSum', 'IsLocalDiffeomorph', 'ballExteriorChartedSpaceOfHalfSpace']; hits and commands are in `reuse-final-local.log` §32. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['boundaryBallExteriorDiffeomorphSum', 'IsLocalDiffeomorph', 'ballExteriorChartedSpaceOfHalfSpace'], plus open-PR queries. Nonzero open-PR hits: {'boundaryBallExteriorDiffeomorphSum': [70406], 'IsLocalDiffeomorph': [74573, 69595, 70405, 73226, 66794, 70406, 59996, 38919, 38736, 73220, 73189, 70404, 72026, 72891, 68988], 'ballExteriorChartedSpaceOfHalfSpace': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 13-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 2/2 `have`s; 3 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d032-goal`: `letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr haveI := isManifold_ballExteriorChartedSpaceOfHalfSpace hφ hφd hk hr (𝓡∂ (n + 1)).boundary (TauCeti.ballExterior φ r) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ (↥((𝓡∂ (n + 1)).boundary X) ⊕ Metric.sphere (0 : E) 1)`; queries {'mathlib': 'q0226-mathlib', 'current': 'q0227-current', 'base': 'q0228-base'}.
  - `have this (anonymous)` at line 483, inferred proposition; complete proof term `isManifold_ballExteriorChartedSpaceOfHalfSpace hφ hφd hk hr` searched as `d032-have-483-this-1-term` with queries {'mathlib': 'q0229-mathlib', 'current': 'q0230-current', 'base': 'q0231-base'}.
  - `have _hφi` at line 484, inferred proposition; complete proof term `hφd.range_subset_interior hk0` searched as `d032-have-484-_h-i-2-term` with queries {'mathlib': 'q0232-mathlib', 'current': 'q0233-current', 'base': 'q0234-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'k (implicit) : WithTop ℕ∞', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hφd (explicit) : IsLocalDiffeomorph (modelWithCornersSelf ℝ E) (modelWithCornersEuclideanHalfSpace (n + 1)) k φ', 'hk (explicit) : k ≤ ↑⊤', 'hr (explicit) : 0 < r', 'hk0 (explicit) : k ≠ 0']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X', 'IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) k X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 13 lines (limit 50).

## 33. `coe_boundaryBallExteriorDiffeomorphSum_symm_apply_inl`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:492–504`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} {k : WithTop ℕ∞}
  [inst_6 : IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) k X] (hφ : Topology.IsOpenEmbedding φ)
  (hφd : IsLocalDiffeomorph (modelWithCornersSelf ℝ E) (modelWithCornersEuclideanHalfSpace (n + 1)) k φ) (hk : k ≤ ↑⊤)
  (hr : 0 < r) (hk0 : k ≠ 0) (x : ↑(ModelWithCorners.boundary X)),
  ↑↑((hφ.boundaryBallExteriorDiffeomorphSum hφd hk hr hk0).symm (Sum.inl x)) = ↑x
```
Lean binder metadata: 19 total, 12 non-instance, 7 instance.
- Q1 checked — full-Mathlib searches for ['coe_boundaryBallExteriorDiffeomorphSum_symm_apply_inl', 'boundaryBallExteriorDiffeomorphSum', 'IsLocalDiffeomorph', 'ballExteriorChartedSpaceOfHalfSpace']; hits and commands are in `reuse-final-local.log` §33. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['coe_boundaryBallExteriorDiffeomorphSum_symm_apply_inl', 'boundaryBallExteriorDiffeomorphSum', 'IsLocalDiffeomorph', 'ballExteriorChartedSpaceOfHalfSpace'], plus open-PR queries. Nonzero open-PR hits: {'boundaryBallExteriorDiffeomorphSum': [70406], 'IsLocalDiffeomorph': [74573, 69595, 70405, 73226, 66794, 70406, 59996, 38919, 38736, 73220, 73189, 70404, 72026, 72891, 68988], 'ballExteriorChartedSpaceOfHalfSpace': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 13-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 2/2 `have`s; 3 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d033-goal`: `letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr haveI := isManifold_ballExteriorChartedSpaceOfHalfSpace hφ hφd hk hr ((boundaryBallExteriorDiffeomorphSum hφ hφd hk hr hk0).symm (.inl x)).val.val = x.val`; queries {'mathlib': 'q0235-mathlib', 'current': 'q0236-current', 'base': 'q0237-base'}.
  - `have this (anonymous)` at line 500, inferred proposition; complete proof term `isManifold_ballExteriorChartedSpaceOfHalfSpace hφ hφd hk hr` searched as `d033-have-500-this-1-term` with queries {'mathlib': 'q0229-mathlib', 'current': 'q0230-current', 'base': 'q0231-base'}.
  - `have _hφi` at line 501, inferred proposition; complete proof term `hφd.range_subset_interior hk0` searched as `d033-have-501-_h-i-2-term` with queries {'mathlib': 'q0232-mathlib', 'current': 'q0233-current', 'base': 'q0234-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'k (implicit) : WithTop ℕ∞', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hφd (explicit) : IsLocalDiffeomorph (modelWithCornersSelf ℝ E) (modelWithCornersEuclideanHalfSpace (n + 1)) k φ', 'hk (explicit) : k ≤ ↑⊤', 'hr (explicit) : 0 < r', 'hk0 (explicit) : k ≠ 0', 'x (explicit) : ↑(ModelWithCorners.boundary X)']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X', 'IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) k X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 13 lines (limit 50).

## 34. `coe_boundaryBallExteriorDiffeomorphSum_symm_apply_inr`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:509–522`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} {k : WithTop ℕ∞}
  [inst_6 : IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) k X] (hφ : Topology.IsOpenEmbedding φ)
  (hφd : IsLocalDiffeomorph (modelWithCornersSelf ℝ E) (modelWithCornersEuclideanHalfSpace (n + 1)) k φ) (hk : k ≤ ↑⊤)
  (hr : 0 < r) (hk0 : k ≠ 0) (u : ↑(Metric.sphere 0 1)),
  ↑↑((hφ.boundaryBallExteriorDiffeomorphSum hφd hk hr hk0).symm (Sum.inr u)) = φ (r • ↑u)
```
Lean binder metadata: 19 total, 12 non-instance, 7 instance.
- Q1 checked — full-Mathlib searches for ['coe_boundaryBallExteriorDiffeomorphSum_symm_apply_inr', 'boundaryBallExteriorDiffeomorphSum', 'IsLocalDiffeomorph', 'Metric.sphere']; hits and commands are in `reuse-final-local.log` §34. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['coe_boundaryBallExteriorDiffeomorphSum_symm_apply_inr', 'boundaryBallExteriorDiffeomorphSum', 'IsLocalDiffeomorph', 'Metric.sphere'], plus open-PR queries. Nonzero open-PR hits: {'boundaryBallExteriorDiffeomorphSum': [70406], 'IsLocalDiffeomorph': [74573, 69595, 70405, 73226, 66794, 70406, 59996, 38919, 38736, 73220, 73189, 70404, 72026, 72891, 68988], 'Metric.sphere': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 14-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 2/2 `have`s; 3 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d034-goal`: `letI := hφ.ballExteriorChartedSpaceOfHalfSpace (n := n) hr haveI := isManifold_ballExteriorChartedSpaceOfHalfSpace hφ hφd hk hr ((boundaryBallExteriorDiffeomorphSum hφ hφd hk hr hk0).symm (.inr u)).val.val = φ (r • (u : E))`; queries {'mathlib': 'q0238-mathlib', 'current': 'q0239-current', 'base': 'q0240-base'}.
  - `have this (anonymous)` at line 518, inferred proposition; complete proof term `isManifold_ballExteriorChartedSpaceOfHalfSpace hφ hφd hk hr` searched as `d034-have-518-this-1-term` with queries {'mathlib': 'q0229-mathlib', 'current': 'q0230-current', 'base': 'q0231-base'}.
  - `have _hφi` at line 519, inferred proposition; complete proof term `hφd.range_subset_interior hk0` searched as `d034-have-519-_h-i-2-term` with queries {'mathlib': 'q0232-mathlib', 'current': 'q0233-current', 'base': 'q0234-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'k (implicit) : WithTop ℕ∞', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hφd (explicit) : IsLocalDiffeomorph (modelWithCornersSelf ℝ E) (modelWithCornersEuclideanHalfSpace (n + 1)) k φ', 'hk (explicit) : k ≤ ↑⊤', 'hr (explicit) : 0 < r', 'hk0 (explicit) : k ≠ 0', 'u (explicit) : ↑(Metric.sphere 0 1)']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X', 'IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) k X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 14 lines (limit 50).

## 35. `boundaryBallExteriorDiffeomorphSum_apply_of_eq`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:526–542`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} {k : WithTop ℕ∞}
  [inst_6 : IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) k X] (hφ : Topology.IsOpenEmbedding φ)
  (hφd : IsLocalDiffeomorph (modelWithCornersSelf ℝ E) (modelWithCornersEuclideanHalfSpace (n + 1)) k φ) (hk : k ≤ ↑⊤)
  (hr : 0 < r) (hk0 : k ≠ 0) (q : ↑(ModelWithCorners.boundary ↑(TauCeti.ballExterior φ r))) (u : ↑(Metric.sphere 0 1)),
  ↑↑q = φ (r • ↑u) → (hφ.boundaryBallExteriorDiffeomorphSum hφd hk hr hk0) q = Sum.inr u
```
Lean binder metadata: 21 total, 14 non-instance, 7 instance.
- Q1 checked — full-Mathlib searches for ['boundaryBallExteriorDiffeomorphSum_apply_of_eq', 'boundaryBallExteriorDiffeomorphSum', 'IsLocalDiffeomorph', 'ballExteriorChartedSpaceOfHalfSpace']; hits and commands are in `reuse-final-local.log` §35. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['boundaryBallExteriorDiffeomorphSum_apply_of_eq', 'boundaryBallExteriorDiffeomorphSum', 'IsLocalDiffeomorph', 'ballExteriorChartedSpaceOfHalfSpace'], plus open-PR queries. Nonzero open-PR hits: {'boundaryBallExteriorDiffeomorphSum_apply_of_eq': [70406], 'boundaryBallExteriorDiffeomorphSum': [70406], 'IsLocalDiffeomorph': [74573, 69595, 70405, 73226, 66794, 70406, 59996, 38919, 38736, 73220, 73189, 70404, 72026, 72891, 68988], 'ballExteriorChartedSpaceOfHalfSpace': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 17-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 3/3 `have`s; 5 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d035-goal`: `boundaryBallExteriorDiffeomorphSum hφ hφd hk hr hk0 q = .inr u`; queries {'mathlib': 'q0241-mathlib', 'current': 'q0242-current', 'base': 'q0243-base'}.
  - `have this (anonymous)` at line 536, inferred proposition; complete proof term `isManifold_ballExteriorChartedSpaceOfHalfSpace hφ hφd hk hr` searched as `d035-have-536-this-1-term` with queries {'mathlib': 'q0229-mathlib', 'current': 'q0230-current', 'base': 'q0231-base'}.
  - `have _hφi` at line 537, inferred proposition; complete proof term `hφd.range_subset_interior hk0` searched as `d035-have-537-_h-i-2-term` with queries {'mathlib': 'q0232-mathlib', 'current': 'q0233-current', 'base': 'q0234-base'}.
  - `have hq` at line 538: proposition `(q.val.val : X) ∈ range (f φ r)` searched as `d035-have-538-hq-3-prop` with queries {'mathlib': 'q0160-mathlib', 'current': 'q0161-current', 'base': 'q0162-base'}; complete proof term `⟨u, hu.symm⟩` searched as `d035-have-538-hq-3-term` with queries {'mathlib': 'q0244-mathlib', 'current': 'q0245-current', 'base': 'q0246-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'k (implicit) : WithTop ℕ∞', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hφd (explicit) : IsLocalDiffeomorph (modelWithCornersSelf ℝ E) (modelWithCornersEuclideanHalfSpace (n + 1)) k φ', 'hk (explicit) : k ≤ ↑⊤', 'hr (explicit) : 0 < r', 'hk0 (explicit) : k ≠ 0', 'q (explicit) : ↑(ModelWithCorners.boundary ↑(TauCeti.ballExterior φ r))', 'u (explicit) : ↑(Metric.sphere 0 1)', 'hu (explicit) : ↑↑q = φ (r • ↑u)']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X', 'IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) k X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 17 lines (limit 50).

## 36. `boundaryBallExteriorDiffeomorphSum_apply_of_mem_boundary`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:547–561`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} {k : WithTop ℕ∞}
  [inst_6 : IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) k X] (hφ : Topology.IsOpenEmbedding φ)
  (hφd : IsLocalDiffeomorph (modelWithCornersSelf ℝ E) (modelWithCornersEuclideanHalfSpace (n + 1)) k φ) (hk : k ≤ ↑⊤)
  (hr : 0 < r) (hk0 : k ≠ 0) (q : ↑(ModelWithCorners.boundary ↑(TauCeti.ballExterior φ r)))
  (hx : ↑↑q ∈ ModelWithCorners.boundary X), (hφ.boundaryBallExteriorDiffeomorphSum hφd hk hr hk0) q = Sum.inl ⟨↑↑q, hx⟩
```
Lean binder metadata: 20 total, 13 non-instance, 7 instance.
- Q1 checked — full-Mathlib searches for ['boundaryBallExteriorDiffeomorphSum_apply_of_mem_boundary', 'boundaryBallExteriorDiffeomorphSum', 'IsLocalDiffeomorph', 'ballExteriorChartedSpaceOfHalfSpace']; hits and commands are in `reuse-final-local.log` §36. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['boundaryBallExteriorDiffeomorphSum_apply_of_mem_boundary', 'boundaryBallExteriorDiffeomorphSum', 'IsLocalDiffeomorph', 'ballExteriorChartedSpaceOfHalfSpace'], plus open-PR queries. Nonzero open-PR hits: {'boundaryBallExteriorDiffeomorphSum': [70406], 'IsLocalDiffeomorph': [74573, 69595, 70405, 73226, 66794, 70406, 59996, 38919, 38736, 73220, 73189, 70404, 72026, 72891, 68988], 'ballExteriorChartedSpaceOfHalfSpace': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 15-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 3/3 `have`s; 5 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d036-goal`: `boundaryBallExteriorDiffeomorphSum hφ hφd hk hr hk0 q = .inl ⟨q.val.val, hx⟩`; queries {'mathlib': 'q0247-mathlib', 'current': 'q0248-current', 'base': 'q0249-base'}.
  - `have this (anonymous)` at line 557, inferred proposition; complete proof term `isManifold_ballExteriorChartedSpaceOfHalfSpace hφ hφd hk hr` searched as `d036-have-557-this-1-term` with queries {'mathlib': 'q0229-mathlib', 'current': 'q0230-current', 'base': 'q0231-base'}.
  - `have _hφi` at line 558, inferred proposition; complete proof term `hφd.range_subset_interior hk0` searched as `d036-have-558-_h-i-2-term` with queries {'mathlib': 'q0232-mathlib', 'current': 'q0233-current', 'base': 'q0234-base'}.
  - `have hq` at line 559: proposition `(q.val.val : X) ∉ range (f φ r)` searched as `d036-have-559-hq-3-prop` with queries {'mathlib': 'q0250-mathlib', 'current': 'q0251-current', 'base': 'q0252-base'}; complete proof term `notMem_range_of_mem_boundary _hφi hx` searched as `d036-have-559-hq-3-term` with queries {'mathlib': 'q0253-mathlib', 'current': 'q0254-current', 'base': 'q0255-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'k (implicit) : WithTop ℕ∞', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hφd (explicit) : IsLocalDiffeomorph (modelWithCornersSelf ℝ E) (modelWithCornersEuclideanHalfSpace (n + 1)) k φ', 'hk (explicit) : k ≤ ↑⊤', 'hr (explicit) : 0 < r', 'hk0 (explicit) : k ≠ 0', 'q (explicit) : ↑(ModelWithCorners.boundary ↑(TauCeti.ballExterior φ r))', 'hx (explicit) : ↑↑q ∈ ModelWithCorners.boundary X']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X', 'IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) k X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 15 lines (limit 50).

## 37. `nonempty_boundary_ballExteriorChartedSpaceOfHalfSpace`

`TauCeti/Geometry/Manifold/Boundary/BallExterior/BoundarySum.lean:565–573`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {E : Type u_1} {X : Type u_2} {n : ℕ} [inst : NormedAddCommGroup E] [inst_1 : TopologicalSpace X]
  [inst_2 : InnerProductSpace ℝ E] [inst_3 : Fact (Module.finrank ℝ E = n + 1)] [inst_4 : T2Space X]
  [inst_5 : ChartedSpace (EuclideanHalfSpace (n + 1)) X] {φ : E → X} {r : ℝ} (hφ : Topology.IsOpenEmbedding φ)
  (hr : 0 < r), Nonempty ↑(ModelWithCorners.boundary ↑(TauCeti.ballExterior φ r))
```
Lean binder metadata: 13 total, 7 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['nonempty_boundary_ballExteriorChartedSpaceOfHalfSpace', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior', 'Metric.sphere']; hits and commands are in `reuse-final-local.log` §37. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['nonempty_boundary_ballExteriorChartedSpaceOfHalfSpace', 'ballExteriorChartedSpaceOfHalfSpace', 'ballExterior', 'Metric.sphere'], plus open-PR queries. Nonzero open-PR hits: {'nonempty_boundary_ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExteriorChartedSpaceOfHalfSpace': [70406], 'ballExterior': [70406, 70405], 'Metric.sphere': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 9-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 1/1 `have`s; 3 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d037-goal`: `letI := ballExteriorChartedSpaceOfHalfSpace (n := n) hφ hr Nonempty ((𝓡∂ (n + 1)).boundary (TauCeti.ballExterior φ r))`; queries {'mathlib': 'q0256-mathlib', 'current': 'q0257-current', 'base': 'q0258-base'}.
  - `have this (anonymous)` at line 570: proposition `Nontrivial E` searched as `d037-have-570-this-1-prop` with queries {'mathlib': 'q0259-mathlib', 'current': 'q0260-current', 'base': 'q0261-base'}; complete proof term `Module.nontrivial_of_finrank_eq_succ (R := ℝ) (n := n) Fact.out` searched as `d037-have-570-this-1-term` with queries {'mathlib': 'q0262-mathlib', 'current': 'q0263-current', 'base': 'q0264-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['E (implicit) : Type u_1', 'X (implicit) : Type u_2', 'n (implicit) : ℕ', 'φ (implicit) : E → X', 'r (implicit) : ℝ', 'hφ (explicit) : Topology.IsOpenEmbedding φ', 'hr (explicit) : 0 < r']; instance binder types reviewed from Lean local declarations: ['NormedAddCommGroup E', 'TopologicalSpace X', 'InnerProductSpace ℝ E', 'Fact (Module.finrank ℝ E = n + 1)', 'T2Space X', 'ChartedSpace (EuclideanHalfSpace (n + 1)) X']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 9 lines (limit 50).

## 38. `IsLocalDiffeomorph.range_subset_interior`

`TauCeti/Geometry/Manifold/Boundary/Basic.lean:122–137`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {𝕜 : Type u_1} [inst : NontriviallyNormedField 𝕜] {E : Type u_2} [inst_1 : NormedAddCommGroup E]
  [inst_2 : NormedSpace 𝕜 E] {H : Type u_3} [inst_3 : TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : Type u_4}
  [inst_4 : TopologicalSpace M] [inst_5 : ChartedSpace H M] [BoundarylessManifold I M] {F : Type u_5}
  [inst_7 : NormedAddCommGroup F] [inst_8 : NormedSpace 𝕜 F] {G : Type u_6} [inst_9 : TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} {N : Type u_7} [inst_10 : TopologicalSpace N] [inst_11 : ChartedSpace G N]
  {k : WithTop ℕ∞} {f : M → N}, IsLocalDiffeomorph I J k f → k ≠ 0 → Set.range f ⊆ ModelWithCorners.interior N
```
Lean binder metadata: 25 total, 13 non-instance, 12 instance.
- Q1 checked — full-Mathlib searches for ['range_subset_interior', 'IsLocalDiffeomorph', 'preimage_interior']; hits and commands are in `reuse-final-local.log` §38. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['range_subset_interior', 'IsLocalDiffeomorph', 'preimage_interior'], plus open-PR queries. Nonzero open-PR hits: {'range_subset_interior': [70406], 'IsLocalDiffeomorph': [74573, 69595, 70405, 73226, 66794, 70406, 59996, 38919, 38736, 73220, 73189, 70404, 72026, 72891, 68988], 'preimage_interior': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 16-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 1/1 `have`s; 3 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d038-goal`: `Set.range f ⊆ J.interior N`; queries {'mathlib': 'q0265-mathlib', 'current': 'q0266-current', 'base': 'q0267-base'}.
  - `have hx` at line 134: proposition `x ∈ f ⁻¹' J.interior N` searched as `d038-have-134-hx-1-prop` with queries {'mathlib': 'q0268-mathlib', 'current': 'q0269-current', 'base': 'q0270-base'}; complete proof term `by rw [hf.preimage_interior hk, ModelWithCorners.interior_eq_univ] exact Set.mem_univ _` searched as `d038-have-134-hx-1-term` with queries {'mathlib': 'q0271-mathlib', 'current': 'q0272-current', 'base': 'q0273-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['𝕜 (implicit) : Type u_1', 'E (implicit) : Type u_2', 'H (implicit) : Type u_3', 'I (implicit) : ModelWithCorners 𝕜 E H', 'M (implicit) : Type u_4', 'F (implicit) : Type u_5', 'G (implicit) : Type u_6', 'J (implicit) : ModelWithCorners 𝕜 F G', 'N (implicit) : Type u_7', 'k (implicit) : WithTop ℕ∞', 'f (implicit) : M → N', 'hf (explicit) : IsLocalDiffeomorph I J k f', 'hk (explicit) : k ≠ 0']; instance binder types reviewed from Lean local declarations: ['NontriviallyNormedField 𝕜', 'NormedAddCommGroup E', 'NormedSpace 𝕜 E', 'TopologicalSpace H', 'TopologicalSpace M', 'ChartedSpace H M', 'BoundarylessManifold I M', 'NormedAddCommGroup F', 'NormedSpace 𝕜 F', 'TopologicalSpace G', 'TopologicalSpace N', 'ChartedSpace G N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 16 lines (limit 50).

## 39. `collarPiece`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:117–122`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
{M : Type u_1} →
  {N : Type u_2} → {b : N × ℝ → M} → {C : Set M} → b ⁻¹' C = Set.univ ×ˢ Set.Ici 0 → N × EuclideanHalfSpace 1 → ↑C
```
Lean binder metadata: 6 total, 6 non-instance, 0 instance.
- Q1 checked — full-Mathlib searches for ['collarPiece', 'codRestrict']; hits and commands are in `reuse-final-local.log` §39. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['collarPiece', 'codRestrict'], plus open-PR queries. Nonzero open-PR hits: {'collarPiece': [70406], 'codRestrict': [75835, 75453, 73254, 75469, 74636, 74823, 72968, 74714, 74331, 60474, 73292, 71972, 73391, 75181, 75036, 74352, 75358, 64708, 61416, 75322, 75711, 75066, 74571, 75606, 72697, 75343, 70405, 46362, 75087, 73252, 73376, 74628, 68751, 70380, 67552, 72112, 72426, 69948, 73644, 68037, 66586, 74402, 70711, 71121, 63782]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 6-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 1/1 `have`s; 3 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d039-goal`: `N × EuclideanHalfSpace 1 → C`; queries {'mathlib': 'q0274-mathlib', 'current': 'q0275-current', 'base': 'q0276-base'}.
  - `have hp` at line 119: proposition `(p.1, p.2.val 0) ∈ b ⁻¹' C` searched as `d039-have-119-hp-1-prop` with queries {'mathlib': 'q0277-mathlib', 'current': 'q0278-current', 'base': 'q0279-base'}; complete proof term `by rw [hC] exact ⟨mem_univ _, p.2.property⟩` searched as `d039-have-119-hp-1-term` with queries {'mathlib': 'q0280-mathlib', 'current': 'q0281-current', 'base': 'q0282-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'a._@._internal._hyg.0 (explicit) : N × EuclideanHalfSpace 1']; instance binder types reviewed from Lean local declarations: none. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 6 lines (limit 50).

## 40. `coe_collarPiece`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:128–130`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {M : Type u_1} {N : Type u_2} {b : N × ℝ → M} {C : Set M} (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0)
  (p : N × EuclideanHalfSpace 1), ↑(TauCeti.IsBicollar.collarPiece hC p) = b (p.1, (↑p.2).ofLp 0)
```
Lean binder metadata: 6 total, 6 non-instance, 0 instance.
- Q1 checked — full-Mathlib searches for ['coe_collarPiece', 'collarPiece']; hits and commands are in `reuse-final-local.log` §40. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['coe_collarPiece', 'collarPiece'], plus open-PR queries. Nonzero open-PR hits: {'coe_collarPiece': [70406], 'collarPiece': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse: not applicable — recomputed declaration span 3 ≤ 5 lines; declaration-specific Q1/Q2 searches above still apply.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'p (explicit) : N × EuclideanHalfSpace 1']; instance binder types reviewed from Lean local declarations: none. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 3 lines (limit 50).

## 41. `isOpenEmbedding_collarPiece`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:133–152`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N] {f : N → M} {b : N × ℝ → M}
  {C : Set M},
  TauCeti.IsBicollar f b →
    ∀ (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0), Topology.IsOpenEmbedding (TauCeti.IsBicollar.collarPiece hC)
```
Lean binder metadata: 9 total, 7 non-instance, 2 instance.
- Q1 checked — full-Mathlib searches for ['isOpenEmbedding_collarPiece', 'isOpenEmbedding', 'collarPiece']; hits and commands are in `reuse-final-local.log` §41. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['isOpenEmbedding_collarPiece', 'isOpenEmbedding', 'collarPiece'], plus open-PR queries. Nonzero open-PR hits: {'isOpenEmbedding': [75479, 73138, 70574, 59996, 69595, 75527, 72406, 74319, 66794, 70405, 74610, 74159, 73337, 70406, 74403, 74712, 71674, 75705, 74235, 73668, 72426, 73292, 72026, 63343, 70679, 70795, 65926, 57083, 58173], 'collarPiece': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 20-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 3/3 `have`s; 7 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d041-goal`: `IsOpenEmbedding (collarPiece hC)`; queries {'mathlib': 'q0283-mathlib', 'current': 'q0284-current', 'base': 'q0285-base'}.
  - `have hcoord` at line 135: proposition `IsEmbedding fun s : EuclideanHalfSpace 1 => s.val 0` searched as `d041-have-135-hcoord-1-prop` with queries {'mathlib': 'q0286-mathlib', 'current': 'q0287-current', 'base': 'q0288-base'}; complete proof term `Function.LeftInverse.isEmbedding EuclideanHalfSpace.normalRay_normalCoord EuclideanHalfSpace.continuous_normalRay (by fun_prop)` searched as `d041-have-135-hcoord-1-term` with queries {'mathlib': 'q0289-mathlib', 'current': 'q0290-current', 'base': 'q0291-base'}.
  - `have hrange` at line 140: proposition `range (collarPiece hC) = Subtype.val ⁻¹' range b` searched as `d041-have-140-hrange-2-prop` with queries {'mathlib': 'q0292-mathlib', 'current': 'q0293-current', 'base': 'q0294-base'}; complete proof term `by ext x refine ⟨?_, fun ⟨p, hp⟩ => ?_⟩ · rintro ⟨p, rfl⟩ exact ⟨_, (coe_collarPiece hC p).symm⟩ · have hp' : p ∈ b ⁻¹' C := by rw [mem_preimage, hp] exact x.property rw [hC] at hp' refine ⟨(p.1, EuclideanHalfSpace.normalRay p.2), Subtype.ext ?_⟩ rw [coe_collarPiece, EuclideanHalfSpace.normalRay_coe_apply, max_eq_left hp'.2, ← hp]` searched as `d041-have-140-hrange-2-term` with queries {'mathlib': 'q0295-mathlib', 'current': 'q0296-current', 'base': 'q0297-base'}.
  - `have hp'` at line 145: proposition `p ∈ b ⁻¹' C` searched as `d041-have-145-hp-3-prop` with queries {'mathlib': 'q0298-mathlib', 'current': 'q0299-current', 'base': 'q0300-base'}; complete proof term `by rw [mem_preimage, hp] exact x.property` searched as `d041-have-145-hp-3-term` with queries {'mathlib': 'q0301-mathlib', 'current': 'q0302-current', 'base': 'q0303-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0"]; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 20 lines (limit 50).

## 42. `collarPiece_apply_zero`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:155–157`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N] {f : N → M} {b : N × ℝ → M}
  {C : Set M},
  TauCeti.IsBicollar f b →
    ∀ (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (y : N), ↑(TauCeti.IsBicollar.collarPiece hC (y, 0)) = f y
```
Lean binder metadata: 10 total, 8 non-instance, 2 instance.
- Q1 checked — full-Mathlib searches for ['collarPiece_apply_zero', 'collarPiece']; hits and commands are in `reuse-final-local.log` §42. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['collarPiece_apply_zero', 'collarPiece'], plus open-PR queries. Nonzero open-PR hits: {'collarPiece': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse: not applicable — recomputed declaration span 3 ≤ 5 lines; declaration-specific Q1/Q2 searches above still apply.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'y (explicit) : N']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 3 lines (limit 50).

## 43. `collarChart`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:162–167`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
{n : ℕ} →
  {M : Type u_1} →
    {N : Type u_2} →
      [inst : TopologicalSpace M] →
        [inst_1 : TopologicalSpace N] →
          [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] →
            {f : N → M} →
              {b : N × ℝ → M} →
                {C : Set M} →
                  b ⁻¹' C = Set.univ ×ˢ Set.Ici 0 →
                    TauCeti.IsBicollar f b → N → OpenPartialHomeomorph (↑C) (EuclideanHalfSpace (n + 1))
```
Lean binder metadata: 12 total, 9 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['collarChart', 'OpenPartialHomeomorph', 'isOpenEmbedding']; hits and commands are in `reuse-final-local.log` §43. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['collarChart', 'OpenPartialHomeomorph', 'isOpenEmbedding'], plus open-PR queries. Nonzero open-PR hits: {'collarChart': [70406], 'OpenPartialHomeomorph': [75479, 58901, 73138, 72559, 75307, 74907, 72405, 72922, 70371, 46346, 74319, 65980, 70711, 73668, 70405, 74159, 74588, 69990, 73819, 70406, 65969, 64868, 69595], 'isOpenEmbedding': [75479, 73138, 70574, 59996, 69595, 75527, 72406, 74319, 66794, 70405, 74610, 74159, 73337, 70406, 74403, 74712, 71674, 75705, 74235, 73668, 72426, 73292, 72026, 63343, 70679, 70795, 65926, 57083, 58173]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 6-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d043-goal`: `OpenPartialHomeomorph C (EuclideanHalfSpace (n + 1))`; queries {'mathlib': 'q0304-mathlib', 'current': 'q0305-current', 'base': 'q0306-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'hb (explicit) : TauCeti.IsBicollar f b', 'y (explicit) : N']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 6 lines (limit 50).

## 44. `mem_collarChart_source_of_eq`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:190–193`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M}
  (hb : TauCeti.IsBicollar f b) (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (y : N) {x : ↑C},
  ↑x = f y → x ∈ (TauCeti.IsBicollar.collarChart hC hb y).source
```
Lean binder metadata: 14 total, 11 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['mem_collarChart_source_of_eq', 'collarChart', 'collarChart_spec']; hits and commands are in `reuse-final-local.log` §44. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['mem_collarChart_source_of_eq', 'collarChart', 'collarChart_spec'], plus open-PR queries. Nonzero open-PR hits: {'collarChart': [70406], 'collarChart_spec': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse: not applicable — recomputed declaration span 4 ≤ 5 lines; declaration-specific Q1/Q2 searches above still apply.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'y (explicit) : N', 'x (implicit) : ↑C', 'hx (explicit) : ↑x = f y']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 4 lines (limit 50).

## 45. `collarChart_apply_zero_of_eq`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:196–199`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M}
  (hb : TauCeti.IsBicollar f b) (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (y : N) {x : ↑C},
  ↑x = f y → (↑(↑(TauCeti.IsBicollar.collarChart hC hb y) x)).ofLp 0 = 0
```
Lean binder metadata: 14 total, 11 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['collarChart_apply_zero_of_eq', 'collarChart', 'collarChart_spec']; hits and commands are in `reuse-final-local.log` §45. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['collarChart_apply_zero_of_eq', 'collarChart', 'collarChart_spec'], plus open-PR queries. Nonzero open-PR hits: {'collarChart': [70406], 'collarChart_spec': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse: not applicable — recomputed declaration span 4 ≤ 5 lines; declaration-specific Q1/Q2 searches above still apply.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'y (explicit) : N', 'x (implicit) : ↑C', 'hx (explicit) : ↑x = f y']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 4 lines (limit 50).

## 46. `inclusion_sdiff_symm_apply`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:207–213`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] {f : N → M} {C : Set M} (hCo : IsOpen (C \ Set.range f))
  [inst_1 : Nonempty ↑(C \ Set.range f)] {c : ↑C} (hc : ↑c ∉ Set.range f),
  ↑(Topology.IsOpenEmbedding.toOpenPartialHomeomorph (Set.inclusion ⋯) ⋯).symm c = ⟨↑c, ⋯⟩
```
Lean binder metadata: 9 total, 7 non-instance, 2 instance.
- Q1 checked — full-Mathlib searches for ['inclusion_sdiff_symm_apply', 'isOpenEmbedding', 'OpenPartialHomeomorph']; hits and commands are in `reuse-final-local.log` §46. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['inclusion_sdiff_symm_apply', 'isOpenEmbedding', 'OpenPartialHomeomorph'], plus open-PR queries. Nonzero open-PR hits: {'inclusion_sdiff_symm_apply': [70406], 'isOpenEmbedding': [75479, 73138, 70574, 59996, 69595, 75527, 72406, 74319, 66794, 70405, 74610, 74159, 73337, 70406, 74403, 74712, 71674, 75705, 74235, 73668, 72426, 73292, 72026, 63343, 70679, 70795, 65926, 57083, 58173], 'OpenPartialHomeomorph': [75479, 58901, 73138, 72559, 75307, 74907, 72405, 72922, 70371, 46346, 74319, 65980, 70711, 73668, 70405, 74159, 74588, 69990, 73819, 70406, 65969, 64868, 69595]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 7-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d046-goal`: `((isOpenEmbedding_inclusion_sdiff hCo).toOpenPartialHomeomorph _).symm c = ⟨c, c.property, hc⟩`; queries {'mathlib': 'q0307-mathlib', 'current': 'q0308-current', 'base': 'q0309-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'C (implicit) : Set M', 'hCo (explicit) : IsOpen (C \\ Set.range f)', 'c (implicit) : ↑C', 'hc (explicit) : ↑c ∉ Set.range f']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'Nonempty ↑(C \\ Set.range f)']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 7 lines (limit 50).

## 47. `offRangeChart`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:217–222`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
{n : ℕ} →
  {M : Type u_1} →
    {N : Type u_2} →
      [inst : TopologicalSpace M] →
        {f : N → M} →
          {C : Set M} →
            IsOpen (C \ Set.range f) →
              (x : ↑C) →
                ↑x ∉ Set.range f →
                  OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)) →
                    OpenPartialHomeomorph (↑C) (EuclideanHalfSpace (n + 1))
```
Lean binder metadata: 10 total, 9 non-instance, 1 instance.
- Q1 checked — full-Mathlib searches for ['offRangeChart', 'OpenPartialHomeomorph', 'isOpenEmbedding']; hits and commands are in `reuse-final-local.log` §47. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['offRangeChart', 'OpenPartialHomeomorph', 'isOpenEmbedding'], plus open-PR queries. Nonzero open-PR hits: {'offRangeChart': [70406], 'OpenPartialHomeomorph': [75479, 58901, 73138, 72559, 75307, 74907, 72405, 72922, 70371, 46346, 74319, 65980, 70711, 73668, 70405, 74159, 74588, 69990, 73819, 70406, 65969, 64868, 69595], 'isOpenEmbedding': [75479, 73138, 70574, 59996, 69595, 75527, 72406, 74319, 66794, 70405, 74610, 74159, 73337, 70406, 74403, 74712, 71674, 75705, 74235, 73668, 72426, 73292, 72026, 63343, 70679, 70795, 65926, 57083, 58173]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 6-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d047-goal`: `OpenPartialHomeomorph C (EuclideanHalfSpace (n + 1))`; queries {'mathlib': 'q0304-mathlib', 'current': 'q0305-current', 'base': 'q0306-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'C (implicit) : Set M', 'hCo (explicit) : IsOpen (C \\ Set.range f)', 'x (explicit) : ↑C', 'hx (explicit) : ↑x ∉ Set.range f', 'e (explicit) : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 6 lines (limit 50).

## 48. `offRangeChart_apply`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:226–232`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] {f : N → M} {C : Set M}
  (hCo : IsOpen (C \ Set.range f)) (x : ↑C) (hx : ↑x ∉ Set.range f)
  (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))) {c : ↑C},
  ↑c ∉ Set.range f → ↑(TauCeti.IsBicollar.offRangeChart hCo x hx e) c = ↑e ↑c
```
Lean binder metadata: 12 total, 11 non-instance, 1 instance.
- Q1 checked — full-Mathlib searches for ['offRangeChart_apply', 'offRangeChart', 'OpenPartialHomeomorph']; hits and commands are in `reuse-final-local.log` §48. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['offRangeChart_apply', 'offRangeChart', 'OpenPartialHomeomorph'], plus open-PR queries. Nonzero open-PR hits: {'offRangeChart': [70406], 'OpenPartialHomeomorph': [75479, 58901, 73138, 72559, 75307, 74907, 72405, 72922, 70371, 46346, 74319, 65980, 70711, 73668, 70405, 74159, 74588, 69990, 73819, 70406, 65969, 64868, 69595]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 7-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 2/2 `have`s; 4 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d048-goal`: `offRangeChart (n := n) hCo x hx e c = e c`; queries {'mathlib': 'q0310-mathlib', 'current': 'q0311-current', 'base': 'q0312-base'}.
  - `have this (anonymous)` at line 229: proposition `Nonempty ↥(C \ range f)` searched as `d048-have-229-this-1-prop` with queries {'mathlib': 'q0313-mathlib', 'current': 'q0314-current', 'base': 'q0315-base'}; complete proof term `⟨⟨x, x.property, hx⟩⟩` searched as `d048-have-229-this-1-term` with queries {'mathlib': 'q0316-mathlib', 'current': 'q0317-current', 'base': 'q0318-base'}.
  - `have hsymm` at line 230, inferred proposition; complete proof term `inclusion_sdiff_symm_apply hCo hc` searched as `d048-have-230-hsymm-2-term` with queries {'mathlib': 'q0319-mathlib', 'current': 'q0320-current', 'base': 'q0321-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'C (implicit) : Set M', 'hCo (explicit) : IsOpen (C \\ Set.range f)', 'x (explicit) : ↑C', 'hx (explicit) : ↑x ∉ Set.range f', 'e (explicit) : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))', 'c (implicit) : ↑C', 'hc (explicit) : ↑c ∉ Set.range f']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 7 lines (limit 50).

## 49. `mem_offRangeChart_source_iff`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:237–256`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] {f : N → M} {C : Set M}
  (hCo : IsOpen (C \ Set.range f)) (x : ↑C) (hx : ↑x ∉ Set.range f)
  (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))) {c : ↑C},
  c ∈ (TauCeti.IsBicollar.offRangeChart hCo x hx e).source ↔ ↑c ∉ Set.range f ∧ ↑c ∈ e.source
```
Lean binder metadata: 11 total, 10 non-instance, 1 instance.
- Q1 checked — full-Mathlib searches for ['mem_offRangeChart_source_iff', 'offRangeChart', 'OpenPartialHomeomorph']; hits and commands are in `reuse-final-local.log` §49. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['mem_offRangeChart_source_iff', 'offRangeChart', 'OpenPartialHomeomorph'], plus open-PR queries. Nonzero open-PR hits: {'mem_offRangeChart_source_iff': [70406], 'offRangeChart': [70406], 'OpenPartialHomeomorph': [75479, 58901, 73138, 72559, 75307, 74907, 72405, 72922, 70371, 46346, 74319, 65980, 70711, 73668, 70405, 74159, 74588, 69990, 73819, 70406, 65969, 64868, 69595]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 20-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 2/2 `have`s; 4 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d049-goal`: `c ∈ (offRangeChart (n := n) hCo x hx e).source ↔ (c : M) ∉ range f ∧ (c : M) ∈ e.source`; queries {'mathlib': 'q0322-mathlib', 'current': 'q0323-current', 'base': 'q0324-base'}.
  - `have this (anonymous)` at line 241: proposition `Nonempty ↥(C \ range f)` searched as `d049-have-241-this-1-prop` with queries {'mathlib': 'q0313-mathlib', 'current': 'q0314-current', 'base': 'q0315-base'}; complete proof term `⟨⟨x, x.property, hx⟩⟩` searched as `d049-have-241-this-1-term` with queries {'mathlib': 'q0316-mathlib', 'current': 'q0317-current', 'base': 'q0318-base'}.
  - `have hsymm` at line 251, inferred proposition; complete proof term `inclusion_sdiff_symm_apply hCo hc` searched as `d049-have-251-hsymm-2-term` with queries {'mathlib': 'q0319-mathlib', 'current': 'q0320-current', 'base': 'q0321-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'C (implicit) : Set M', 'hCo (explicit) : IsOpen (C \\ Set.range f)', 'x (explicit) : ↑C', 'hx (explicit) : ↑x ∉ Set.range f', 'e (explicit) : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))', 'c (implicit) : ↑C']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 20 lines (limit 50).

## 50. `mem_target_and_coe_symm_eq_of_mem_offRangeChart_target`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:261–275`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] {f : N → M} {C : Set M}
  (hCo : IsOpen (C \ Set.range f)) (x : ↑C) (hx : ↑x ∉ Set.range f)
  (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))) {z : EuclideanHalfSpace (n + 1)},
  z ∈ (TauCeti.IsBicollar.offRangeChart hCo x hx e).target →
    z ∈ e.target ∧ ↑(↑(TauCeti.IsBicollar.offRangeChart hCo x hx e).symm z) = ↑e.symm z
```
Lean binder metadata: 12 total, 11 non-instance, 1 instance.
- Q1 checked — full-Mathlib searches for ['mem_target_and_coe_symm_eq_of_mem_offRangeChart_target', 'offRangeChart', 'OpenPartialHomeomorph']; hits and commands are in `reuse-final-local.log` §50. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['mem_target_and_coe_symm_eq_of_mem_offRangeChart_target', 'offRangeChart', 'OpenPartialHomeomorph'], plus open-PR queries. Nonzero open-PR hits: {'offRangeChart': [70406], 'OpenPartialHomeomorph': [75479, 58901, 73138, 72559, 75307, 74907, 72405, 72922, 70371, 46346, 74319, 65980, 70711, 73668, 70405, 74159, 74588, 69990, 73819, 70406, 65969, 64868, 69595]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 15-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 1/1 `have`s; 3 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d050-goal`: `z ∈ e.target ∧ ((offRangeChart (n := n) hCo x hx e).symm z : M) = e.symm z`; queries {'mathlib': 'q0325-mathlib', 'current': 'q0326-current', 'base': 'q0327-base'}.
  - `have this (anonymous)` at line 266: proposition `Nonempty ↥(C \ range f)` searched as `d050-have-266-this-1-prop` with queries {'mathlib': 'q0313-mathlib', 'current': 'q0314-current', 'base': 'q0315-base'}; complete proof term `⟨⟨x, x.property, hx⟩⟩` searched as `d050-have-266-this-1-term` with queries {'mathlib': 'q0316-mathlib', 'current': 'q0317-current', 'base': 'q0318-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'C (implicit) : Set M', 'hCo (explicit) : IsOpen (C \\ Set.range f)', 'x (explicit) : ↑C', 'hx (explicit) : ↑x ∉ Set.range f', 'e (explicit) : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))', 'z (implicit) : EuclideanHalfSpace (n + 1)', 'hz (explicit) : z ∈ (TauCeti.IsBicollar.offRangeChart hCo x hx e).target']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 15 lines (limit 50).

## 51. `mem_target_of_mem_offRangeChart_target`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:280–284`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] {f : N → M} {C : Set M}
  (hCo : IsOpen (C \ Set.range f)) (x : ↑C) (hx : ↑x ∉ Set.range f)
  (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))) {z : EuclideanHalfSpace (n + 1)},
  z ∈ (TauCeti.IsBicollar.offRangeChart hCo x hx e).target → z ∈ e.target
```
Lean binder metadata: 12 total, 11 non-instance, 1 instance.
- Q1 checked — full-Mathlib searches for ['mem_target_of_mem_offRangeChart_target', 'mem_target_and_coe_symm_eq_of_mem_offRangeChart_target', 'offRangeChart']; hits and commands are in `reuse-final-local.log` §51. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['mem_target_of_mem_offRangeChart_target', 'mem_target_and_coe_symm_eq_of_mem_offRangeChart_target', 'offRangeChart'], plus open-PR queries. Nonzero open-PR hits: {'offRangeChart': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse: not applicable — recomputed declaration span 5 ≤ 5 lines; declaration-specific Q1/Q2 searches above still apply.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'C (implicit) : Set M', 'hCo (explicit) : IsOpen (C \\ Set.range f)', 'x (explicit) : ↑C', 'hx (explicit) : ↑x ∉ Set.range f', 'e (explicit) : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))', 'z (implicit) : EuclideanHalfSpace (n + 1)', 'hz (explicit) : z ∈ (TauCeti.IsBicollar.offRangeChart hCo x hx e).target']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 5 lines (limit 50).

## 52. `coe_offRangeChart_symm_apply_of_mem_target`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:289–293`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] {f : N → M} {C : Set M}
  (hCo : IsOpen (C \ Set.range f)) (x : ↑C) (hx : ↑x ∉ Set.range f)
  (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))) {z : EuclideanHalfSpace (n + 1)},
  z ∈ (TauCeti.IsBicollar.offRangeChart hCo x hx e).target →
    ↑(↑(TauCeti.IsBicollar.offRangeChart hCo x hx e).symm z) = ↑e.symm z
```
Lean binder metadata: 12 total, 11 non-instance, 1 instance.
- Q1 checked — full-Mathlib searches for ['coe_offRangeChart_symm_apply_of_mem_target', 'mem_target_and_coe_symm_eq_of_mem_offRangeChart_target', 'offRangeChart']; hits and commands are in `reuse-final-local.log` §52. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['coe_offRangeChart_symm_apply_of_mem_target', 'mem_target_and_coe_symm_eq_of_mem_offRangeChart_target', 'offRangeChart'], plus open-PR queries. Nonzero open-PR hits: {'offRangeChart': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse: not applicable — recomputed declaration span 5 ≤ 5 lines; declaration-specific Q1/Q2 searches above still apply.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'C (implicit) : Set M', 'hCo (explicit) : IsOpen (C \\ Set.range f)', 'x (explicit) : ↑C', 'hx (explicit) : ↑x ∉ Set.range f', 'e (explicit) : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))', 'z (implicit) : EuclideanHalfSpace (n + 1)', 'hz (explicit) : z ∈ (TauCeti.IsBicollar.offRangeChart hCo x hx e).target']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 5 lines (limit 50).

## 53. `atlasChart`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:296–301`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
{n : ℕ} →
  {M : Type u_1} →
    {N : Type u_2} →
      [inst : TopologicalSpace M] →
        [inst_1 : TopologicalSpace N] →
          [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] →
            {f : N → M} →
              {b : N × ℝ → M} →
                {C : Set M} →
                  TauCeti.IsBicollar f b →
                    b ⁻¹' C = Set.univ ×ˢ Set.Ici 0 →
                      IsOpen (C \ Set.range f) →
                        ((x : ↑C) → ↑x ∉ Set.range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))) →
                          ↑C → OpenPartialHomeomorph (↑C) (EuclideanHalfSpace (n + 1))
```
Lean binder metadata: 14 total, 11 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['atlasChart', 'OpenPartialHomeomorph', 'collarChart']; hits and commands are in `reuse-final-local.log` §53. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['atlasChart', 'OpenPartialHomeomorph', 'collarChart'], plus open-PR queries. Nonzero open-PR hits: {'OpenPartialHomeomorph': [75479, 58901, 73138, 72559, 75307, 74907, 72405, 72922, 70371, 46346, 74319, 65980, 70711, 73668, 70405, 74159, 74588, 69990, 73819, 70406, 65969, 64868, 69595], 'collarChart': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 6-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d053-goal`: `OpenPartialHomeomorph C (EuclideanHalfSpace (n + 1))`; queries {'mathlib': 'q0304-mathlib', 'current': 'q0305-current', 'base': 'q0306-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'hCo (explicit) : IsOpen (C \\ Set.range f)', 'e (explicit) : (x : ↑C) → ↑x ∉ Set.range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))', 'x (explicit) : ↑C']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 6 lines (limit 50).

## 54. `mem_atlasChart_source`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:303–312`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M}
  (hb : TauCeti.IsBicollar f b) (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (hCo : IsOpen (C \ Set.range f))
  (e : (x : ↑C) → ↑x ∉ Set.range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))),
  (∀ (x : ↑C) (hx : ↑x ∉ Set.range f), ↑x ∈ (e x hx).source) →
    ∀ (x : ↑C), x ∈ (TauCeti.IsBicollar.atlasChart✝ hb hC hCo e x).source
```
Lean binder metadata: 15 total, 12 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['mem_atlasChart_source', 'atlasChart', 'OpenPartialHomeomorph']; hits and commands are in `reuse-final-local.log` §54. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['mem_atlasChart_source', 'atlasChart', 'OpenPartialHomeomorph'], plus open-PR queries. Nonzero open-PR hits: {'OpenPartialHomeomorph': [75479, 58901, 73138, 72559, 75307, 74907, 72405, 72922, 70371, 46346, 74319, 65980, 70711, 73668, 70405, 74159, 74588, 69990, 73819, 70406, 65969, 64868, 69595]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 10-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d054-goal`: `x ∈ (atlasChart (n := n) hb hC hCo e x).source`; queries {'mathlib': 'q0328-mathlib', 'current': 'q0329-current', 'base': 'q0330-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'hCo (explicit) : IsOpen (C \\ Set.range f)', 'e (explicit) : (x : ↑C) → ↑x ∉ Set.range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))', 'he (explicit) : ∀ (x : ↑C) (hx : ↑x ∉ Set.range f), ↑x ∈ (e x hx).source', 'x (explicit) : ↑C']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 10 lines (limit 50).

## 55. `atlasChart_spec`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:314–326`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M}
  (hb : TauCeti.IsBicollar f b) (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (hCo : IsOpen (C \ Set.range f)) {D : Set M}
  (e : (x : ↑C) → ↑x ∉ Set.range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))),
  (∀ (x : ↑C) (hx : ↑x ∉ Set.range f), ↑x ∈ (e x hx).source) →
    (∀ (x : ↑C) (hx : ↑x ∉ Set.range f), (↑(↑(e x hx) ↑x)).ofLp 0 = 0 ↔ ↑x ∈ D) →
      ∀ (x : ↑C),
        x ∈ (TauCeti.IsBicollar.atlasChart✝ hb hC hCo e x).source ∧
          ((↑(↑(TauCeti.IsBicollar.atlasChart✝ hb hC hCo e x) x)).ofLp 0 = 0 ↔ ↑x ∈ Set.range f ∪ D)
```
Lean binder metadata: 17 total, 14 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['atlasChart_spec', 'atlasChart', 'OpenPartialHomeomorph']; hits and commands are in `reuse-final-local.log` §55. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['atlasChart_spec', 'atlasChart', 'OpenPartialHomeomorph'], plus open-PR queries. Nonzero open-PR hits: {'OpenPartialHomeomorph': [75479, 58901, 73138, 72559, 75307, 74907, 72405, 72922, 70371, 46346, 74319, 65980, 70711, 73668, 70405, 74159, 74588, 69990, 73819, 70406, 65969, 64868, 69595]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 13-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d055-goal`: `x ∈ (atlasChart (n := n) hb hC hCo e x).source ∧ ((atlasChart (n := n) hb hC hCo e x x).val 0 = 0 ↔ (x : M) ∈ range f ∪ D)`; queries {'mathlib': 'q0331-mathlib', 'current': 'q0332-current', 'base': 'q0333-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'hCo (explicit) : IsOpen (C \\ Set.range f)', 'D (implicit) : Set M', 'e (explicit) : (x : ↑C) → ↑x ∉ Set.range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))', 'he (explicit) : ∀ (x : ↑C) (hx : ↑x ∉ Set.range f), ↑x ∈ (e x hx).source', 'he0 (explicit) : ∀ (x : ↑C) (hx : ↑x ∉ Set.range f), (↑(↑(e x hx) ↑x)).ofLp 0 = 0 ↔ ↑x ∈ D', 'x (explicit) : ↑C']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 13 lines (limit 50).

## 56. `sideChartedSpaceOfCharts`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:331–339`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
{n : ℕ} →
  {M : Type u_1} →
    {N : Type u_2} →
      [inst : TopologicalSpace M] →
        [inst_1 : TopologicalSpace N] →
          [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] →
            {f : N → M} →
              {b : N × ℝ → M} →
                {C : Set M} →
                  TauCeti.IsBicollar f b →
                    b ⁻¹' C = Set.univ ×ˢ Set.Ici 0 →
                      IsOpen (C \ Set.range f) →
                        (e : (x : ↑C) → ↑x ∉ Set.range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))) →
                          (∀ (x : ↑C) (hx : ↑x ∉ Set.range f), ↑x ∈ (e x hx).source) →
                            ChartedSpace (EuclideanHalfSpace (n + 1)) ↑C
```
Lean binder metadata: 14 total, 11 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['sideChartedSpaceOfCharts', 'sideChartedSpace', 'OpenPartialHomeomorph']; hits and commands are in `reuse-final-local.log` §56. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['sideChartedSpaceOfCharts', 'sideChartedSpace', 'OpenPartialHomeomorph'], plus open-PR queries. Nonzero open-PR hits: {'sideChartedSpaceOfCharts': [70406], 'sideChartedSpace': [70406, 70405], 'OpenPartialHomeomorph': [75479, 58901, 73138, 72559, 75307, 74907, 72405, 72922, 70371, 46346, 74319, 65980, 70711, 73668, 70405, 74159, 74588, 69990, 73819, 70406, 65969, 64868, 69595]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 9-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d056-goal`: `ChartedSpace (EuclideanHalfSpace (n + 1)) C`; queries {'mathlib': 'q0334-mathlib', 'current': 'q0335-current', 'base': 'q0336-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'hCo (explicit) : IsOpen (C \\ Set.range f)', 'e (explicit) : (x : ↑C) → ↑x ∉ Set.range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))', 'he (explicit) : ∀ (x : ↑C) (hx : ↑x ∉ Set.range f), ↑x ∈ (e x hx).source']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 9 lines (limit 50).

## 57. `sideChartedSpaceOfCharts_chartAt`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:344–351`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M}
  (hb : TauCeti.IsBicollar f b) (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (hCo : IsOpen (C \ Set.range f))
  (e : (x : ↑C) → ↑x ∉ Set.range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
  (he : ∀ (x : ↑C) (hx : ↑x ∉ Set.range f), ↑x ∈ (e x hx).source) (x : ↑C),
  chartAt (EuclideanHalfSpace (n + 1)) x =
    if h : ↑x ∈ Set.range f then TauCeti.IsBicollar.collarChart hC hb (Exists.choose h)
    else TauCeti.IsBicollar.offRangeChart hCo x h (e x h)
```
Lean binder metadata: 15 total, 12 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['sideChartedSpaceOfCharts_chartAt', 'sideChartedSpaceOfCharts', 'sideChartedSpace', 'OpenPartialHomeomorph']; hits and commands are in `reuse-final-local.log` §57. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['sideChartedSpaceOfCharts_chartAt', 'sideChartedSpaceOfCharts', 'sideChartedSpace', 'OpenPartialHomeomorph'], plus open-PR queries. Nonzero open-PR hits: {'sideChartedSpaceOfCharts_chartAt': [70406], 'sideChartedSpaceOfCharts': [70406], 'sideChartedSpace': [70406, 70405], 'OpenPartialHomeomorph': [75479, 58901, 73138, 72559, 75307, 74907, 72405, 72922, 70371, 46346, 74319, 65980, 70711, 73668, 70405, 74159, 74588, 69990, 73819, 70406, 65969, 64868, 69595]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 8-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d057-goal`: `letI := sideChartedSpaceOfCharts (n := n) hb hC hCo e he chartAt (EuclideanHalfSpace (n + 1)) x = if h : (x : M) ∈ range f then collarChart hC hb h.choose else offRangeChart hCo x h (e x h)`; queries {'mathlib': 'q0337-mathlib', 'current': 'q0338-current', 'base': 'q0339-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'hCo (explicit) : IsOpen (C \\ Set.range f)', 'e (explicit) : (x : ↑C) → ↑x ∉ Set.range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))', 'he (explicit) : ∀ (x : ↑C) (hx : ↑x ∉ Set.range f), ↑x ∈ (e x hx).source', 'x (explicit) : ↑C']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 8 lines (limit 50).

## 58. `boundary_sideChartedSpaceOfCharts`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:355–367`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M}
  (hb : TauCeti.IsBicollar f b) (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (hCo : IsOpen (C \ Set.range f)) {D : Set M}
  (e : (x : ↑C) → ↑x ∉ Set.range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
  (he : ∀ (x : ↑C) (hx : ↑x ∉ Set.range f), ↑x ∈ (e x hx).source),
  (∀ (x : ↑C) (hx : ↑x ∉ Set.range f), (↑(↑(e x hx) ↑x)).ofLp 0 = 0 ↔ ↑x ∈ D) →
    ModelWithCorners.boundary ↑C = Subtype.val ⁻¹' (Set.range f ∪ D)
```
Lean binder metadata: 16 total, 13 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['boundary_sideChartedSpaceOfCharts', 'sideChartedSpaceOfCharts', 'sideChartedSpace', 'OpenPartialHomeomorph']; hits and commands are in `reuse-final-local.log` §58. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['boundary_sideChartedSpaceOfCharts', 'sideChartedSpaceOfCharts', 'sideChartedSpace', 'OpenPartialHomeomorph'], plus open-PR queries. Nonzero open-PR hits: {'boundary_sideChartedSpaceOfCharts': [70406], 'sideChartedSpaceOfCharts': [70406], 'sideChartedSpace': [70406, 70405], 'OpenPartialHomeomorph': [75479, 58901, 73138, 72559, 75307, 74907, 72405, 72922, 70371, 46346, 74319, 65980, 70711, 73668, 70405, 74159, 74588, 69990, 73819, 70406, 65969, 64868, 69595]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 13-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d058-goal`: `letI := sideChartedSpaceOfCharts (n := n) hb hC hCo e he (𝓡∂ (n + 1)).boundary C = Subtype.val ⁻¹' (range f ∪ D)`; queries {'mathlib': 'q0340-mathlib', 'current': 'q0341-current', 'base': 'q0342-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'hCo (explicit) : IsOpen (C \\ Set.range f)', 'D (implicit) : Set M', 'e (explicit) : (x : ↑C) → ↑x ∉ Set.range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))', 'he (explicit) : ∀ (x : ↑C) (hx : ↑x ∉ Set.range f), ↑x ∈ (e x hx).source', 'he0 (explicit) : ∀ (x : ↑C) (hx : ↑x ∉ Set.range f), (↑(↑(e x hx) ↑x)).ofLp 0 = 0 ↔ ↑x ∈ D']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 13 lines (limit 50).

## 59. `interior_sideChartedSpaceOfCharts`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:371–380`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M}
  (hb : TauCeti.IsBicollar f b) (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (hCo : IsOpen (C \ Set.range f)) {D : Set M}
  (e : (x : ↑C) → ↑x ∉ Set.range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
  (he : ∀ (x : ↑C) (hx : ↑x ∉ Set.range f), ↑x ∈ (e x hx).source),
  (∀ (x : ↑C) (hx : ↑x ∉ Set.range f), (↑(↑(e x hx) ↑x)).ofLp 0 = 0 ↔ ↑x ∈ D) →
    ModelWithCorners.interior ↑C = Subtype.val ⁻¹' (Set.range f ∪ D)ᶜ
```
Lean binder metadata: 16 total, 13 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['interior_sideChartedSpaceOfCharts', 'sideChartedSpaceOfCharts', 'sideChartedSpace', 'OpenPartialHomeomorph']; hits and commands are in `reuse-final-local.log` §59. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['interior_sideChartedSpaceOfCharts', 'sideChartedSpaceOfCharts', 'sideChartedSpace', 'OpenPartialHomeomorph'], plus open-PR queries. Nonzero open-PR hits: {'interior_sideChartedSpaceOfCharts': [70406], 'sideChartedSpaceOfCharts': [70406], 'sideChartedSpace': [70406, 70405], 'OpenPartialHomeomorph': [75479, 58901, 73138, 72559, 75307, 74907, 72405, 72922, 70371, 46346, 74319, 65980, 70711, 73668, 70405, 74159, 74588, 69990, 73819, 70406, 65969, 64868, 69595]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 10-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d059-goal`: `letI := sideChartedSpaceOfCharts (n := n) hb hC hCo e he (𝓡∂ (n + 1)).interior C = Subtype.val ⁻¹' (range f ∪ D)ᶜ`; queries {'mathlib': 'q0343-mathlib', 'current': 'q0344-current', 'base': 'q0345-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'hCo (explicit) : IsOpen (C \\ Set.range f)', 'D (implicit) : Set M', 'e (explicit) : (x : ↑C) → ↑x ∉ Set.range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))', 'he (explicit) : ∀ (x : ↑C) (hx : ↑x ∉ Set.range f), ↑x ∈ (e x hx).source', 'he0 (explicit) : ∀ (x : ↑C) (hx : ↑x ∉ Set.range f), (↑(↑(e x hx) ↑x)).ofLp 0 = 0 ↔ ↑x ∈ D']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 10 lines (limit 50).

## 60. `sideOffRangeChart`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:386–388`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
{n : ℕ} →
  {M : Type u_1} →
    [inst : TopologicalSpace M] →
      {C : Set M} →
        [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] → ↑C → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))
```
Lean binder metadata: 6 total, 4 non-instance, 2 instance.
- Q1 checked — full-Mathlib searches for ['sideOffRangeChart', 'OpenPartialHomeomorph', 'isOpenEmbedding']; hits and commands are in `reuse-final-local.log` §60. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['sideOffRangeChart', 'OpenPartialHomeomorph', 'isOpenEmbedding'], plus open-PR queries. Nonzero open-PR hits: {'OpenPartialHomeomorph': [75479, 58901, 73138, 72559, 75307, 74907, 72405, 72922, 70371, 46346, 74319, 65980, 70711, 73668, 70405, 74159, 74588, 69990, 73819, 70406, 65969, 64868, 69595], 'isOpenEmbedding': [75479, 73138, 70574, 59996, 69595, 75527, 72406, 74319, 66794, 70405, 74610, 74159, 73337, 70406, 74403, 74712, 71674, 75705, 74235, 73668, 72426, 73292, 72026, 63343, 70679, 70795, 65926, 57083, 58173]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse: not applicable — recomputed declaration span 3 ≤ 5 lines; declaration-specific Q1/Q2 searches above still apply.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'C (implicit) : Set M', 'x (explicit) : ↑C']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 3 lines (limit 50).

## 61. `mem_sideOffRangeChart_source`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:390–392`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} [inst : TopologicalSpace M] {C : Set M}
  [inst_1 : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] (x : ↑C),
  ↑x ∈ (TauCeti.IsBicollar.sideOffRangeChart✝ x).source
```
Lean binder metadata: 6 total, 4 non-instance, 2 instance.
- Q1 checked — full-Mathlib searches for ['mem_sideOffRangeChart_source', 'sideOffRangeChart']; hits and commands are in `reuse-final-local.log` §61. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['mem_sideOffRangeChart_source', 'sideOffRangeChart'], plus open-PR queries. Nonzero open-PR hits: none. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse: not applicable — recomputed declaration span 3 ≤ 5 lines; declaration-specific Q1/Q2 searches above still apply.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'C (implicit) : Set M', 'x (explicit) : ↑C']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 3 lines (limit 50).

## 62. `sideOffRangeChart_val_zero`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:394–396`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} [inst : TopologicalSpace M] {C : Set M}
  [inst_1 : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] (x : ↑C),
  (↑(↑(TauCeti.IsBicollar.sideOffRangeChart✝ x) ↑x)).ofLp 0 = 0 ↔ ↑x ∈ ∅
```
Lean binder metadata: 6 total, 4 non-instance, 2 instance.
- Q1 checked — full-Mathlib searches for ['sideOffRangeChart_val_zero', 'sideOffRangeChart']; hits and commands are in `reuse-final-local.log` §62. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['sideOffRangeChart_val_zero', 'sideOffRangeChart'], plus open-PR queries. Nonzero open-PR hits: none. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse: not applicable — recomputed declaration span 3 ≤ 5 lines; declaration-specific Q1/Q2 searches above still apply.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'C (implicit) : Set M', 'x (explicit) : ↑C']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 3 lines (limit 50).

## 63. `sideChartedSpace`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:403–406`; public; first-line-unchanged body edit: `true`.

Statement and all binders reviewed:

```lean
{n : ℕ} →
  {M : Type u_1} →
    {N : Type u_2} →
      [inst : TopologicalSpace M] →
        [inst_1 : TopologicalSpace N] →
          [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] →
            {f : N → M} →
              {b : N × ℝ → M} →
                {C : Set M} →
                  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] →
                    TauCeti.IsBicollar f b →
                      b ⁻¹' C = Set.univ ×ˢ Set.Ici 0 →
                        IsOpen (C \ Set.range f) → ChartedSpace (EuclideanHalfSpace (n + 1)) ↑C
```
Lean binder metadata: 13 total, 9 non-instance, 4 instance.
- Q1 checked — full-Mathlib searches for ['sideChartedSpace', 'sideChartedSpaceOfCharts', 'sideOffRangeChart']; hits and commands are in `reuse-final-local.log` §63. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['sideChartedSpace', 'sideChartedSpaceOfCharts', 'sideOffRangeChart'], plus open-PR queries. Nonzero open-PR hits: {'sideChartedSpace': [70406, 70405], 'sideChartedSpaceOfCharts': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse: not applicable — recomputed declaration span 4 ≤ 5 lines; declaration-specific Q1/Q2 searches above still apply.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'hCo (explicit) : IsOpen (C \\ Set.range f)']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N', 'ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 4 lines (limit 50).

## 64. `boundary_sideChartedSpace`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:409–416`; public; first-line-unchanged body edit: `true`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M}
  [inst_3 : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] (hb : TauCeti.IsBicollar f b)
  (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (hCo : IsOpen (C \ Set.range f)),
  ModelWithCorners.boundary ↑C = Subtype.val ⁻¹' Set.range f
```
Lean binder metadata: 13 total, 9 non-instance, 4 instance.
- Q1 checked — full-Mathlib searches for ['boundary_sideChartedSpace', 'sideChartedSpace', 'sideChartedSpaceOfCharts', 'sideOffRangeChart']; hits and commands are in `reuse-final-local.log` §64. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['boundary_sideChartedSpace', 'sideChartedSpace', 'sideChartedSpaceOfCharts', 'sideOffRangeChart'], plus open-PR queries. Nonzero open-PR hits: {'boundary_sideChartedSpace': [70405], 'sideChartedSpace': [70406, 70405], 'sideChartedSpaceOfCharts': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 8-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d064-goal`: `letI := hb.sideChartedSpace (n := n) hC hCo (𝓡∂ (n + 1)).boundary C = Subtype.val ⁻¹' range f`; queries {'mathlib': 'q0346-mathlib', 'current': 'q0347-current', 'base': 'q0348-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'hCo (explicit) : IsOpen (C \\ Set.range f)']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N', 'ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 8 lines (limit 50).

## 65. `interior_sideChartedSpace`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:420–427`; public; first-line-unchanged body edit: `true`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M}
  [inst_3 : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] (hb : TauCeti.IsBicollar f b)
  (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (hCo : IsOpen (C \ Set.range f)),
  ModelWithCorners.interior ↑C = Subtype.val ⁻¹' (Set.range f)ᶜ
```
Lean binder metadata: 13 total, 9 non-instance, 4 instance.
- Q1 checked — full-Mathlib searches for ['interior_sideChartedSpace', 'sideChartedSpace', 'sideChartedSpaceOfCharts', 'sideOffRangeChart']; hits and commands are in `reuse-final-local.log` §65. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['interior_sideChartedSpace', 'sideChartedSpace', 'sideChartedSpaceOfCharts', 'sideOffRangeChart'], plus open-PR queries. Nonzero open-PR hits: {'sideChartedSpace': [70406, 70405], 'sideChartedSpaceOfCharts': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 8-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d065-goal`: `letI := hb.sideChartedSpace (n := n) hC hCo (𝓡∂ (n + 1)).interior C = Subtype.val ⁻¹' (range f)ᶜ`; queries {'mathlib': 'q0349-mathlib', 'current': 'q0350-current', 'base': 'q0351-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'hCo (explicit) : IsOpen (C \\ Set.range f)']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N', 'ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 8 lines (limit 50).

## 66. `collarChart_apply_collarPiece`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:437–446`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M}
  (hb : TauCeti.IsBicollar f b) (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (y : N) (q : N × EuclideanHalfSpace 1),
  ↑(TauCeti.IsBicollar.collarChart hC hb y) (TauCeti.IsBicollar.collarPiece hC q) =
    (TauCeti.EuclideanHalfSpace.collarDiffeomorph n) (↑(chartAt (EuclideanSpace ℝ (Fin n)) y) q.1, q.2)
```
Lean binder metadata: 13 total, 10 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['collarChart_apply_collarPiece', 'collarChart', 'collarPiece']; hits and commands are in `reuse-final-local.log` §66. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['collarChart_apply_collarPiece', 'collarChart', 'collarPiece'], plus open-PR queries. Nonzero open-PR hits: {'collarChart_apply_collarPiece': [70406], 'collarChart': [70406], 'collarPiece': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 10-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 1/1 `have`s; 3 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d066-goal`: `collarChart (n := n) hC hb y (collarPiece hC q) = EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n (chartAt (EuclideanSpace ℝ (Fin n)) y q.1, q.2)`; queries {'mathlib': 'q0352-mathlib', 'current': 'q0353-current', 'base': 'q0354-base'}.
  - `have this (anonymous)` at line 442: proposition `Nonempty (N × EuclideanHalfSpace 1)` searched as `d066-have-442-this-1-prop` with queries {'mathlib': 'q0355-mathlib', 'current': 'q0356-current', 'base': 'q0357-base'}; complete proof term `⟨(y, 0)⟩` searched as `d066-have-442-this-1-term` with queries {'mathlib': 'q0358-mathlib', 'current': 'q0359-current', 'base': 'q0360-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'y (explicit) : N', 'q (explicit) : N × EuclideanHalfSpace 1']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 10 lines (limit 50).

## 67. `collarChart_symm_apply`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:449–455`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M}
  (hb : TauCeti.IsBicollar f b) (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (y : N) (z : EuclideanHalfSpace (n + 1)),
  ↑(TauCeti.IsBicollar.collarChart hC hb y).symm z =
    TauCeti.IsBicollar.collarPiece hC
      (↑(chartAt (EuclideanSpace ℝ (Fin n)) y).symm ((TauCeti.EuclideanHalfSpace.collarDiffeomorph n).symm z).1,
        ((TauCeti.EuclideanHalfSpace.collarDiffeomorph n).symm z).2)
```
Lean binder metadata: 13 total, 10 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['collarChart_symm_apply', 'collarChart', 'collarPiece']; hits and commands are in `reuse-final-local.log` §67. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['collarChart_symm_apply', 'collarChart', 'collarPiece'], plus open-PR queries. Nonzero open-PR hits: {'collarChart': [70406], 'collarPiece': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 7-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d067-goal`: `(collarChart (n := n) hC hb y).symm z = collarPiece hC ((chartAt (EuclideanSpace ℝ (Fin n)) y).symm ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).1, ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).2)`; queries {'mathlib': 'q0361-mathlib', 'current': 'q0362-current', 'base': 'q0363-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'y (explicit) : N', 'z (explicit) : EuclideanHalfSpace (n + 1)']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 7 lines (limit 50).

## 68. `mem_collarChart_target_iff`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:459–464`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M}
  (hb : TauCeti.IsBicollar f b) (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (y : N) {z : EuclideanHalfSpace (n + 1)},
  z ∈ (TauCeti.IsBicollar.collarChart hC hb y).target ↔
    ((TauCeti.EuclideanHalfSpace.collarDiffeomorph n).symm z).1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).target
```
Lean binder metadata: 13 total, 10 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['mem_collarChart_target_iff', 'collarChart', 'collarDiffeomorph']; hits and commands are in `reuse-final-local.log` §68. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['mem_collarChart_target_iff', 'collarChart', 'collarDiffeomorph'], plus open-PR queries. Nonzero open-PR hits: {'mem_collarChart_target_iff': [70406], 'collarChart': [70406], 'collarDiffeomorph': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 6-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d068-goal`: `z ∈ (collarChart (n := n) hC hb y).target ↔ ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).target`; queries {'mathlib': 'q0364-mathlib', 'current': 'q0365-current', 'base': 'q0366-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'y (explicit) : N', 'z (implicit) : EuclideanHalfSpace (n + 1)']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 6 lines (limit 50).

## 69. `collarPiece_mem_collarChart_source_iff`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:469–474`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M}
  (hb : TauCeti.IsBicollar f b) (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (y : N) (q : N × EuclideanHalfSpace 1),
  TauCeti.IsBicollar.collarPiece hC q ∈ (TauCeti.IsBicollar.collarChart hC hb y).source ↔
    q.1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source
```
Lean binder metadata: 13 total, 10 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['collarPiece_mem_collarChart_source_iff', 'collarPiece', 'collarChart']; hits and commands are in `reuse-final-local.log` §69. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['collarPiece_mem_collarChart_source_iff', 'collarPiece', 'collarChart'], plus open-PR queries. Nonzero open-PR hits: {'collarPiece_mem_collarChart_source_iff': [70406], 'collarPiece': [70406], 'collarChart': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 6-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 1/1 `have`s; 3 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d069-goal`: `collarPiece hC q ∈ (collarChart (n := n) hC hb y).source ↔ q.1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source`; queries {'mathlib': 'q0367-mathlib', 'current': 'q0368-current', 'base': 'q0369-base'}.
  - `have this (anonymous)` at line 473: proposition `Nonempty (N × EuclideanHalfSpace 1)` searched as `d069-have-473-this-1-prop` with queries {'mathlib': 'q0355-mathlib', 'current': 'q0356-current', 'base': 'q0357-base'}; complete proof term `⟨(y, 0)⟩` searched as `d069-have-473-this-1-term` with queries {'mathlib': 'q0358-mathlib', 'current': 'q0359-current', 'base': 'q0360-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'y (explicit) : N', 'q (explicit) : N × EuclideanHalfSpace 1']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 6 lines (limit 50).

## 70. `contMDiffAt_collarChart_symm_coe`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:496–513`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {b : N × ℝ → M} {k : WithTop ℕ∞} {F : Type u_3} {H : Type u_4}
  [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F] [inst_5 : TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [inst_6 : ChartedSpace H M] [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) k N],
  ContMDiff ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))).prod (modelWithCornersSelf ℝ ℝ)) I k b →
    ∀ (y : N) {z : EuclideanHalfSpace (n + 1)},
      ((TauCeti.EuclideanHalfSpace.collarDiffeomorph n).symm z).1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).target →
        ContMDiffAt (modelWithCornersEuclideanHalfSpace (n + 1)) I k
          (fun z =>
            b
              (↑(chartAt (EuclideanSpace ℝ (Fin n)) y).symm ((TauCeti.EuclideanHalfSpace.collarDiffeomorph n).symm z).1,
                (↑((TauCeti.EuclideanHalfSpace.collarDiffeomorph n).symm z).2).ofLp 0))
          z
```
Lean binder metadata: 20 total, 12 non-instance, 8 instance.
- Q1 checked — full-Mathlib searches for ['contMDiffAt_collarChart_symm_coe', 'contMDiffAt', 'collarChart', 'collarDiffeomorph', 'ContMDiff']; hits and commands are in `reuse-final-local.log` §70. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['contMDiffAt_collarChart_symm_coe', 'contMDiffAt', 'collarChart', 'collarDiffeomorph', 'ContMDiff'], plus open-PR queries. Nonzero open-PR hits: {'contMDiffAt_collarChart_symm_coe': [70406], 'contMDiffAt': [72023, 64495, 64868, 74160, 73438, 74040, 74434, 72498, 74324, 70691, 64915, 74077, 74335, 70406, 71242, 70404, 74245, 73226, 65397, 71073, 75627, 73202, 72891, 73713, 47310, 72333, 69595, 65980, 66794, 75714, 71416, 70711, 72026, 59819], 'collarChart': [70406], 'collarDiffeomorph': [70406], 'ContMDiff': [75307, 75678, 75322, 74476, 70711, 69141, 74116, 73713, 72026, 75650, 74040, 74077, 70404, 70691, 74434, 74160, 69595, 75627, 74157, 72023, 73524, 73226, 73438, 75414, 74324, 73613, 73558, 73431, 75877, 47310, 74663, 38736, 64885, 74037, 70406, 73005, 74573, 55038, 75714, 46346, 64855, 38919, 70405, 71416, 74068, 73306, 74159, 72891, 75391, 69421]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 18-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 3/3 `have`s; 5 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d070-goal`: `ContMDiffAt (𝓡∂ (n + 1)) I k (fun z ↦ b ((chartAt (EuclideanSpace ℝ (Fin n)) y).symm ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).1, ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).2.val 0)) z`; queries {'mathlib': 'q0370-mathlib', 'current': 'q0371-current', 'base': 'q0372-base'}.
  - `have hp` at line 506, inferred proposition; complete proof term `contMDiffAt_collarChart_symm_pair (k := k) y hz` searched as `d070-have-506-hp-1-term` with queries {'mathlib': 'q0373-mathlib', 'current': 'q0374-current', 'base': 'q0375-base'}.
  - `have hq` at line 507: proposition `ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod 𝓘(ℝ)) k (fun p : N × EuclideanHalfSpace 1 ↦ (p.1, p.2.val 0))` searched as `d070-have-507-hq-2-prop` with queries {'mathlib': 'q0376-mathlib', 'current': 'q0377-current', 'base': 'q0378-base'}; complete proof term `contMDiff_fst.prodMk ((contDiff_piLp_apply 2).contMDiff.comp ((𝓡∂ 1).contMDiff.comp contMDiff_snd)) -- Elaborated without the expected type, which would unify the pair map with `collarDiffeomorph`.` searched as `d070-have-507-hq-2-term` with queries {'mathlib': 'q0379-mathlib', 'current': 'q0380-current', 'base': 'q0381-base'}.
  - `have h` at line 512, inferred proposition; complete proof term `hbd.contMDiffAt.comp z (hq.contMDiffAt.comp z hp)` searched as `d070-have-512-h-3-term` with queries {'mathlib': 'q0382-mathlib', 'current': 'q0383-current', 'base': 'q0384-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'b (implicit) : N × ℝ → M', 'k (implicit) : WithTop ℕ∞', 'F (implicit) : Type u_3', 'H (implicit) : Type u_4', 'I (implicit) : ModelWithCorners ℝ F H', 'hbd (explicit) : ContMDiff ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))).prod (modelWithCornersSelf ℝ ℝ)) I k b', 'y (explicit) : N', 'z (implicit) : EuclideanHalfSpace (n + 1)', 'hz (explicit) : ((TauCeti.EuclideanHalfSpace.collarDiffeomorph n).symm z).1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).target']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N', 'NormedAddCommGroup F', 'NormedSpace ℝ F', 'TopologicalSpace H', 'ChartedSpace H M', 'IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) k N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 18 lines (limit 50).

## 71. `collarChart_symm_mem_collarChart_source`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:529–536`; private; first-line-unchanged body edit: `true`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M}
  (hb : TauCeti.IsBicollar f b) (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (y y' : N) {z : EuclideanHalfSpace (n + 1)},
  ↑(TauCeti.IsBicollar.collarChart hC hb y).symm z ∈ (TauCeti.IsBicollar.collarChart hC hb y').source →
    ↑(chartAt (EuclideanSpace ℝ (Fin n)) y).symm ((TauCeti.EuclideanHalfSpace.collarDiffeomorph n).symm z).1 ∈
      (chartAt (EuclideanSpace ℝ (Fin n)) y').source
```
Lean binder metadata: 15 total, 12 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['collarChart_symm_mem_collarChart_source', 'collarChart', 'collarDiffeomorph']; hits and commands are in `reuse-final-local.log` §71. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['collarChart_symm_mem_collarChart_source', 'collarChart', 'collarDiffeomorph'], plus open-PR queries. Nonzero open-PR hits: {'collarChart_symm_mem_collarChart_source': [70406], 'collarChart': [70406], 'collarDiffeomorph': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 8-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d071-goal`: `(chartAt (EuclideanSpace ℝ (Fin n)) y).symm ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y').source`; queries {'mathlib': 'q0385-mathlib', 'current': 'q0386-current', 'base': 'q0387-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'y (explicit) : N', "y' (explicit) : N", 'z (implicit) : EuclideanHalfSpace (n + 1)', "hz (explicit) : ↑(TauCeti.IsBicollar.collarChart hC hb y).symm z ∈ (TauCeti.IsBicollar.collarChart hC hb y').source"]; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 8 lines (limit 50).

## 72. `contMDiffOn_collarChart_symm_trans_collarChart`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:539–558`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M} {k : WithTop ℕ∞}
  [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) k N] (hb : TauCeti.IsBicollar f b)
  (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (y y' : N),
  ContMDiffOn (modelWithCornersEuclideanHalfSpace (n + 1)) (modelWithCornersEuclideanHalfSpace (n + 1)) k
    (↑((TauCeti.IsBicollar.collarChart hC hb y).symm.trans (TauCeti.IsBicollar.collarChart hC hb y')))
    ((TauCeti.IsBicollar.collarChart hC hb y).symm.trans (TauCeti.IsBicollar.collarChart hC hb y')).source
```
Lean binder metadata: 15 total, 11 non-instance, 4 instance.
- Q1 checked — full-Mathlib searches for ['contMDiffOn_collarChart_symm_trans_collarChart', 'contMDiffOn', 'collarChart', 'collarDiffeomorph']; hits and commands are in `reuse-final-local.log` §72. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['contMDiffOn_collarChart_symm_trans_collarChart', 'contMDiffOn', 'collarChart', 'collarDiffeomorph'], plus open-PR queries. Nonzero open-PR hits: {'contMDiffOn': [70711, 75307, 74476, 74245, 75577, 73189, 70406, 72498, 62642, 74037, 64868, 64842, 64915, 75252, 74335, 72026, 74040, 68988, 70404, 69595, 73226, 70405, 72333, 70691, 65980], 'collarChart': [70406], 'collarDiffeomorph': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 20-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 1/1 `have`s; 3 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d072-goal`: `ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k ((collarChart (n := n) hC hb y).symm ≫ₕ collarChart (n := n) hC hb y') ((collarChart (n := n) hC hb y).symm ≫ₕ collarChart (n := n) hC hb y').source`; queries {'mathlib': 'q0388-mathlib', 'current': 'q0389-current', 'base': 'q0390-base'}.
  - `have hF` at line 546: proposition `⇑((collarChart (n := n) hC hb y).symm ≫ₕ collarChart (n := n) hC hb y') = fun w ↦ EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n (chartAt (EuclideanSpace ℝ (Fin n)) y' ((chartAt (EuclideanSpace ℝ (Fin n)) y).symm ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm w).1), ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm w).2)` searched as `d072-have-546-hF-1-prop` with queries {'mathlib': 'q0391-mathlib', 'current': 'q0392-current', 'base': 'q0393-base'}; complete proof term `by ext1 w rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, collarChart_symm_apply, collarChart_apply_collarPiece]` searched as `d072-have-546-hF-1-term` with queries {'mathlib': 'q0394-mathlib', 'current': 'q0395-current', 'base': 'q0396-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'k (implicit) : WithTop ℕ∞', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'y (explicit) : N', "y' (explicit) : N"]; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N', 'IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) k N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 20 lines (limit 50).

## 73. `contMDiffOn_collarChart_symm_trans_offRangeChart`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:567–594`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M} {k : WithTop ℕ∞}
  {F : Type u_3} {H : Type u_4} [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F] [inst_5 : TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [inst_6 : ChartedSpace H M]
  [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) k N] (hb : TauCeti.IsBicollar f b),
  IsLocalDiffeomorph ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))).prod (modelWithCornersSelf ℝ ℝ)) I k b →
    ∀ (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (hCo : IsOpen (C \ Set.range f)) (y : N) (x : ↑C) (hx : ↑x ∉ Set.range f)
      (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))),
      ContMDiffOn I (modelWithCornersEuclideanHalfSpace (n + 1)) k (↑e) e.source →
        ContMDiffOn (modelWithCornersEuclideanHalfSpace (n + 1)) (modelWithCornersEuclideanHalfSpace (n + 1)) k
          (↑((TauCeti.IsBicollar.collarChart hC hb y).symm.trans (TauCeti.IsBicollar.offRangeChart hCo x hx e)))
          ((TauCeti.IsBicollar.collarChart hC hb y).symm.trans (TauCeti.IsBicollar.offRangeChart hCo x hx e)).source
```
Lean binder metadata: 27 total, 19 non-instance, 8 instance.
- Q1 checked — full-Mathlib searches for ['contMDiffOn_collarChart_symm_trans_offRangeChart', 'contMDiffOn', 'collarChart', 'offRangeChart']; hits and commands are in `reuse-final-local.log` §73. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['contMDiffOn_collarChart_symm_trans_offRangeChart', 'contMDiffOn', 'collarChart', 'offRangeChart'], plus open-PR queries. Nonzero open-PR hits: {'contMDiffOn': [70711, 75307, 74476, 74245, 75577, 73189, 70406, 72498, 62642, 74037, 64868, 64842, 64915, 75252, 74335, 72026, 74040, 68988, 70404, 69595, 73226, 70405, 72333, 70691, 65980], 'collarChart': [70406], 'offRangeChart': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 28-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 2/2 `have`s; 4 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d073-goal`: `ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k ((collarChart (n := n) hC hb y).symm ≫ₕ offRangeChart (n := n) hCo x hx e) ((collarChart (n := n) hC hb y).symm ≫ₕ offRangeChart (n := n) hCo x hx e).source`; queries {'mathlib': 'q0397-mathlib', 'current': 'q0398-current', 'base': 'q0399-base'}.
  - `have hF` at line 575: proposition `∀ w ∈ ((collarChart (n := n) hC hb y).symm ≫ₕ offRangeChart (n := n) hCo x hx e).source, ((collarChart (n := n) hC hb y).symm ≫ₕ offRangeChart (n := n) hCo x hx e) w = e (b ((chartAt (EuclideanSpace ℝ (Fin n)) y).symm ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm w).1, ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm w).2.val 0))` searched as `d073-have-575-hF-1-prop` with queries {'mathlib': 'q0400-mathlib', 'current': 'q0401-current', 'base': 'q0402-base'}; complete proof term `by intro w hw -- Only membership in the target chart's source is needed for the transition formula. replace hw := (mem_target_and_mem_source_of_mem_symm_trans_source hw).2 rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, offRangeChart_apply hCo x hx e ((mem_offRangeChart_source_iff hCo x hx e).1 hw).1, collarChart_symm_apply, coe_collarPiece]` searched as `d073-have-575-hF-1-term` with queries {'mathlib': 'q0403-mathlib', 'current': 'q0404-current', 'base': 'q0405-base'}.
  - `have hzs'` at line 590, inferred proposition; complete proof term `((mem_offRangeChart_source_iff hCo x hx e).1 hzs).2` searched as `d073-have-590-hzs-2-term` with queries {'mathlib': 'q0406-mathlib', 'current': 'q0407-current', 'base': 'q0408-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'k (implicit) : WithTop ℕ∞', 'F (implicit) : Type u_3', 'H (implicit) : Type u_4', 'I (implicit) : ModelWithCorners ℝ F H', 'hb (explicit) : TauCeti.IsBicollar f b', 'hbd (explicit) : IsLocalDiffeomorph ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))).prod (modelWithCornersSelf ℝ ℝ)) I k b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'hCo (explicit) : IsOpen (C \\ Set.range f)', 'y (explicit) : N', 'x (explicit) : ↑C', 'hx (explicit) : ↑x ∉ Set.range f', 'e (explicit) : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))', 'he (explicit) : ContMDiffOn I (modelWithCornersEuclideanHalfSpace (n + 1)) k (↑e) e.source']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N', 'NormedAddCommGroup F', 'NormedSpace ℝ F', 'TopologicalSpace H', 'ChartedSpace H M', 'IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) k N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 28 lines (limit 50).

## 74. `contMDiffOn_offRangeChart_symm_trans_offRangeChart`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:599–626`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] {f : N → M} {C : Set M} {k : WithTop ℕ∞}
  {F : Type u_3} {H : Type u_4} [inst_1 : NormedAddCommGroup F] [inst_2 : NormedSpace ℝ F] [inst_3 : TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [inst_4 : ChartedSpace H M] (hCo : IsOpen (C \ Set.range f)) (x : ↑C)
  (hx : ↑x ∉ Set.range f) (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))),
  ContMDiffOn (modelWithCornersEuclideanHalfSpace (n + 1)) I k (↑e.symm) e.target →
    ∀ (x' : ↑C) (hx' : ↑x' ∉ Set.range f) (e' : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))),
      ContMDiffOn I (modelWithCornersEuclideanHalfSpace (n + 1)) k (↑e') e'.source →
        ContMDiffOn (modelWithCornersEuclideanHalfSpace (n + 1)) (modelWithCornersEuclideanHalfSpace (n + 1)) k
          (↑((TauCeti.IsBicollar.offRangeChart hCo x hx e).symm.trans (TauCeti.IsBicollar.offRangeChart hCo x' hx' e')))
          ((TauCeti.IsBicollar.offRangeChart hCo x hx e).symm.trans
              (TauCeti.IsBicollar.offRangeChart hCo x' hx' e')).source
```
Lean binder metadata: 23 total, 18 non-instance, 5 instance.
- Q1 checked — full-Mathlib searches for ['contMDiffOn_offRangeChart_symm_trans_offRangeChart', 'contMDiffOn', 'offRangeChart', 'OpenPartialHomeomorph']; hits and commands are in `reuse-final-local.log` §74. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['contMDiffOn_offRangeChart_symm_trans_offRangeChart', 'contMDiffOn', 'offRangeChart', 'OpenPartialHomeomorph'], plus open-PR queries. Nonzero open-PR hits: {'contMDiffOn': [70711, 75307, 74476, 74245, 75577, 73189, 70406, 72498, 62642, 74037, 64868, 64842, 64915, 75252, 74335, 72026, 74040, 68988, 70404, 69595, 73226, 70405, 72333, 70691, 65980], 'offRangeChart': [70406], 'OpenPartialHomeomorph': [75479, 58901, 73138, 72559, 75307, 74907, 72405, 72922, 70371, 46346, 74319, 65980, 70711, 73668, 70405, 74159, 74588, 69990, 73819, 70406, 65969, 64868, 69595]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 28-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 4/4 `have`s; 6 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d074-goal`: `ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k ((offRangeChart (n := n) hCo x hx e).symm ≫ₕ offRangeChart (n := n) hCo x' hx' e') ((offRangeChart (n := n) hCo x hx e).symm ≫ₕ offRangeChart (n := n) hCo x' hx' e').source`; queries {'mathlib': 'q0409-mathlib', 'current': 'q0410-current', 'base': 'q0411-base'}.
  - `have hF` at line 609: proposition `∀ w ∈ ((offRangeChart (n := n) hCo x hx e).symm ≫ₕ offRangeChart (n := n) hCo x' hx' e').source, ((offRangeChart (n := n) hCo x hx e).symm ≫ₕ offRangeChart (n := n) hCo x' hx' e') w = e' (e.symm w)` searched as `d074-have-609-hF-1-prop` with queries {'mathlib': 'q0412-mathlib', 'current': 'q0413-current', 'base': 'q0414-base'}; complete proof term `by intro w hw obtain ⟨hwt, hw⟩ := mem_target_and_mem_source_of_mem_symm_trans_source hw rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, offRangeChart_apply hCo x' hx' e' ((mem_offRangeChart_source_iff hCo x' hx' e').1 hw).1, coe_offRangeChart_symm_apply_of_mem_target hCo x hx e hwt]` searched as `d074-have-609-hF-1-term` with queries {'mathlib': 'q0415-mathlib', 'current': 'q0416-current', 'base': 'q0417-base'}.
  - `have hzt'` at line 621, inferred proposition; complete proof term `mem_target_of_mem_offRangeChart_target hCo x hx e hzt` searched as `d074-have-621-hzt-2-term` with queries {'mathlib': 'q0418-mathlib', 'current': 'q0419-current', 'base': 'q0420-base'}.
  - `have hzeq` at line 622, inferred proposition; complete proof term `coe_offRangeChart_symm_apply_of_mem_target hCo x hx e hzt` searched as `d074-have-622-hzeq-3-term` with queries {'mathlib': 'q0421-mathlib', 'current': 'q0422-current', 'base': 'q0423-base'}.
  - `have hzs'` at line 623, inferred proposition; complete proof term `((mem_offRangeChart_source_iff hCo x' hx' e').1 hzs).2` searched as `d074-have-623-hzs-4-term` with queries {'mathlib': 'q0424-mathlib', 'current': 'q0425-current', 'base': 'q0426-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'C (implicit) : Set M', 'k (implicit) : WithTop ℕ∞', 'F (implicit) : Type u_3', 'H (implicit) : Type u_4', 'I (implicit) : ModelWithCorners ℝ F H', 'hCo (explicit) : IsOpen (C \\ Set.range f)', 'x (explicit) : ↑C', 'hx (explicit) : ↑x ∉ Set.range f', 'e (explicit) : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))', 'hes (explicit) : ContMDiffOn (modelWithCornersEuclideanHalfSpace (n + 1)) I k (↑e.symm) e.target', "x' (explicit) : ↑C", "hx' (explicit) : ↑x' ∉ Set.range f", "e' (explicit) : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))", "he' (explicit) : ContMDiffOn I (modelWithCornersEuclideanHalfSpace (n + 1)) k (↑e') e'.source"]; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'NormedAddCommGroup F', 'NormedSpace ℝ F', 'TopologicalSpace H', 'ChartedSpace H M']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 28 lines (limit 50).

## 75. `exists_collarPiece_eq_offRangeChart_symm`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:630–656`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M}
  (hb : TauCeti.IsBicollar f b) (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (hCo : IsOpen (C \ Set.range f)) (x : ↑C)
  (hx : ↑x ∉ Set.range f) (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))) (y : N)
  {w : EuclideanHalfSpace (n + 1)},
  w ∈ ((TauCeti.IsBicollar.offRangeChart hCo x hx e).symm.trans (TauCeti.IsBicollar.collarChart hC hb y)).source →
    ∃ q,
      TauCeti.IsBicollar.collarPiece hC q = ↑(TauCeti.IsBicollar.offRangeChart hCo x hx e).symm w ∧
        q.1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source ∧ 0 < (↑q.2).ofLp 0 ∧ ↑e.symm w = b (q.1, (↑q.2).ofLp 0)
```
Lean binder metadata: 18 total, 15 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['exists_collarPiece_eq_offRangeChart_symm', 'collarPiece', 'offRangeChart']; hits and commands are in `reuse-final-local.log` §75. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['exists_collarPiece_eq_offRangeChart_symm', 'collarPiece', 'offRangeChart'], plus open-PR queries. Nonzero open-PR hits: {'collarPiece': [70406], 'offRangeChart': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 27-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 2/2 `have`s; 5 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d075-goal`: `∃ q, collarPiece hC q = (offRangeChart (n := n) hCo x hx e).symm w ∧ q.1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source ∧ 0 < q.2.val 0 ∧ e.symm w = b (q.1, q.2.val 0)`; queries {'mathlib': 'q0427-mathlib', 'current': 'q0428-current', 'base': 'q0429-base'}.
  - `have hq` at line 645: proposition `collarPiece hC q = (offRangeChart (n := n) hCo x hx e).symm w` searched as `d075-have-645-hq-1-prop` with queries {'mathlib': 'q0430-mathlib', 'current': 'q0431-current', 'base': 'q0432-base'}; complete proof term `by rw [← collarChart_symm_apply] exact (collarChart (n := n) hC hb y).left_inv hws` searched as `d075-have-645-hq-1-term` with queries {'mathlib': 'q0433-mathlib', 'current': 'q0434-current', 'base': 'q0435-base'}.
  - `have hq1` at line 648: proposition `q.1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source` searched as `d075-have-648-hq1-2-prop` with queries {'mathlib': 'q0436-mathlib', 'current': 'q0437-current', 'base': 'q0438-base'}; complete proof term `by rw [← collarPiece_mem_collarChart_source_iff hb hC y q, hq] exact hws` searched as `d075-have-648-hq1-2-term` with queries {'mathlib': 'q0439-mathlib', 'current': 'q0440-current', 'base': 'q0441-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'hb (explicit) : TauCeti.IsBicollar f b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'hCo (explicit) : IsOpen (C \\ Set.range f)', 'x (explicit) : ↑C', 'hx (explicit) : ↑x ∉ Set.range f', 'e (explicit) : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))', 'y (explicit) : N', 'w (implicit) : EuclideanHalfSpace (n + 1)', 'hw (explicit) : w ∈ ((TauCeti.IsBicollar.offRangeChart hCo x hx e).symm.trans (TauCeti.IsBicollar.collarChart hC hb y)).source']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 27 lines (limit 50).

## 76. `contMDiffOn_offRangeChart_symm_trans_collarChart`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:661–700`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M} {k : WithTop ℕ∞}
  {F : Type u_3} {H : Type u_4} [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F] [inst_5 : TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [inst_6 : ChartedSpace H M]
  [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) k N] (hb : TauCeti.IsBicollar f b),
  IsLocalDiffeomorph ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))).prod (modelWithCornersSelf ℝ ℝ)) I k b →
    ∀ (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (hCo : IsOpen (C \ Set.range f)) (x : ↑C) (hx : ↑x ∉ Set.range f)
      (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))),
      ContMDiffOn (modelWithCornersEuclideanHalfSpace (n + 1)) I k (↑e.symm) e.target →
        ∀ (y : N),
          ContMDiffOn (modelWithCornersEuclideanHalfSpace (n + 1)) (modelWithCornersEuclideanHalfSpace (n + 1)) k
            (↑((TauCeti.IsBicollar.offRangeChart hCo x hx e).symm.trans (TauCeti.IsBicollar.collarChart hC hb y)))
            ((TauCeti.IsBicollar.offRangeChart hCo x hx e).symm.trans (TauCeti.IsBicollar.collarChart hC hb y)).source
```
Lean binder metadata: 27 total, 19 non-instance, 8 instance.
- Q1 checked — full-Mathlib searches for ['contMDiffOn_offRangeChart_symm_trans_collarChart', 'contMDiffOn', 'offRangeChart', 'collarChart']; hits and commands are in `reuse-final-local.log` §76. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['contMDiffOn_offRangeChart_symm_trans_collarChart', 'contMDiffOn', 'offRangeChart', 'collarChart'], plus open-PR queries. Nonzero open-PR hits: {'contMDiffOn': [70711, 75307, 74476, 74245, 75577, 73189, 70406, 72498, 62642, 74037, 64868, 64842, 64915, 75252, 74335, 72026, 74040, 68988, 70404, 69595, 73226, 70405, 72333, 70691, 65980], 'offRangeChart': [70406], 'collarChart': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 40-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 5/5 `have`s; 10 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d076-goal`: `ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k ((offRangeChart (n := n) hCo x hx e).symm ≫ₕ collarChart (n := n) hC hb y) ((offRangeChart (n := n) hCo x hx e).symm ≫ₕ collarChart (n := n) hC hb y).source`; queries {'mathlib': 'q0442-mathlib', 'current': 'q0443-current', 'base': 'q0444-base'}.
  - `have this (anonymous)` at line 669: proposition `Nonempty (N × ℝ)` searched as `d076-have-669-this-1-prop` with queries {'mathlib': 'q0445-mathlib', 'current': 'q0446-current', 'base': 'q0447-base'}; complete proof term `⟨(y, 0)⟩` searched as `d076-have-669-this-1-term` with queries {'mathlib': 'q0358-mathlib', 'current': 'q0359-current', 'base': 'q0360-base'}.
  - `have hbinv` at line 670: proposition `invFunOn b univ (b q) = q` searched as `d076-have-670-hbinv-2-prop` with queries {'mathlib': 'q0448-mathlib', 'current': 'q0449-current', 'base': 'q0450-base'}; complete proof term `hb.isOpenEmbedding.injective.injOn.leftInvOn_invFunOn (mem_univ q)` searched as `d076-have-670-hbinv-2-term` with queries {'mathlib': 'q0451-mathlib', 'current': 'q0452-current', 'base': 'q0453-base'}.
  - `have hF` at line 672: proposition `∀ w ∈ ((offRangeChart (n := n) hCo x hx e).symm ≫ₕ collarChart (n := n) hC hb y).source, ((offRangeChart (n := n) hCo x hx e).symm ≫ₕ collarChart (n := n) hC hb y) w = EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n (chartAt (EuclideanSpace ℝ (Fin n)) y (invFunOn b univ (e.symm w)).1, EuclideanHalfSpace.normalRay (invFunOn b univ (e.symm w)).2)` searched as `d076-have-672-hF-3-prop` with queries {'mathlib': 'q0454-mathlib', 'current': 'q0455-current', 'base': 'q0456-base'}; complete proof term `by intro w hw obtain ⟨q, hq, -, -, hσ⟩ := exists_collarPiece_eq_offRangeChart_symm hb hC hCo x hx e y hw rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← hq, collarChart_apply_collarPiece, hσ, hbinv, EuclideanHalfSpace.normalRay_normalCoord]` searched as `d076-have-672-hF-3-term` with queries {'mathlib': 'q0457-mathlib', 'current': 'q0458-current', 'base': 'q0459-base'}.
  - `have hzt'` at line 686, inferred proposition; complete proof term `mem_target_of_mem_offRangeChart_target hCo x hx e hzt` searched as `d076-have-686-hzt-4-term` with queries {'mathlib': 'q0418-mathlib', 'current': 'q0419-current', 'base': 'q0420-base'}.
  - `have hB` at line 687: proposition `ContMDiffAt (𝓡∂ (n + 1)) ((𝓡 n).prod 𝓘(ℝ)) k (fun w ↦ invFunOn b univ (e.symm w)) z` searched as `d076-have-687-hB-5-prop` with queries {'mathlib': 'q0460-mathlib', 'current': 'q0461-current', 'base': 'q0462-base'}; complete proof term `by refine ContMDiffAt.comp z ((IsLocalDiffeomorphOn.contMDiffOn_invFunOn (hbd.isLocalDiffeomorphOn univ) isOpen_univ hb.isOpenEmbedding.injective.injOn).contMDiffAt ?_) (hes.contMDiffAt (e.open_target.mem_nhds hzt')) rw [image_univ] exact hb.isOpenEmbedding.isOpen_range.mem_nhds ⟨_, hσz.symm⟩` searched as `d076-have-687-hB-5-term` with queries {'mathlib': 'q0463-mathlib', 'current': 'q0464-current', 'base': 'q0465-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'k (implicit) : WithTop ℕ∞', 'F (implicit) : Type u_3', 'H (implicit) : Type u_4', 'I (implicit) : ModelWithCorners ℝ F H', 'hb (explicit) : TauCeti.IsBicollar f b', 'hbd (explicit) : IsLocalDiffeomorph ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))).prod (modelWithCornersSelf ℝ ℝ)) I k b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'hCo (explicit) : IsOpen (C \\ Set.range f)', 'x (explicit) : ↑C', 'hx (explicit) : ↑x ∉ Set.range f', 'e (explicit) : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))', 'hes (explicit) : ContMDiffOn (modelWithCornersEuclideanHalfSpace (n + 1)) I k (↑e.symm) e.target', 'y (explicit) : N']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N', 'NormedAddCommGroup F', 'NormedSpace ℝ F', 'TopologicalSpace H', 'ChartedSpace H M', 'IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) k N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 40 lines (limit 50).

## 77. `isManifold_sideChartedSpaceOfCharts`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:704–734`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M} {k : WithTop ℕ∞}
  {F : Type u_3} {H : Type u_4} [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F] [inst_5 : TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [inst_6 : ChartedSpace H M]
  [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) k N] (hb : TauCeti.IsBicollar f b),
  IsLocalDiffeomorph ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))).prod (modelWithCornersSelf ℝ ℝ)) I k b →
    ∀ (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (hCo : IsOpen (C \ Set.range f))
      (e : (x : ↑C) → ↑x ∉ Set.range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
      (he : ∀ (x : ↑C) (hx : ↑x ∉ Set.range f), ↑x ∈ (e x hx).source),
      (∀ (x : ↑C) (hx : ↑x ∉ Set.range f),
          ContMDiffOn I (modelWithCornersEuclideanHalfSpace (n + 1)) k (↑(e x hx)) (e x hx).source) →
        (∀ (x : ↑C) (hx : ↑x ∉ Set.range f),
            ContMDiffOn (modelWithCornersEuclideanHalfSpace (n + 1)) I k (↑(e x hx).symm) (e x hx).target) →
          IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) k ↑C
```
Lean binder metadata: 26 total, 18 non-instance, 8 instance.
- Q1 checked — full-Mathlib searches for ['isManifold_sideChartedSpaceOfCharts', 'sideChartedSpaceOfCharts', 'sideChartedSpace', 'IsLocalDiffeomorph']; hits and commands are in `reuse-final-local.log` §77. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['isManifold_sideChartedSpaceOfCharts', 'sideChartedSpaceOfCharts', 'sideChartedSpace', 'IsLocalDiffeomorph'], plus open-PR queries. Nonzero open-PR hits: {'sideChartedSpaceOfCharts': [70406], 'sideChartedSpace': [70406, 70405], 'IsLocalDiffeomorph': [74573, 69595, 70405, 73226, 66794, 70406, 59996, 38919, 38736, 73220, 73189, 70404, 72026, 72891, 68988]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 31-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 3/3 `have`s; 7 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d077-goal`: `letI := sideChartedSpaceOfCharts (n := n) hb hC hCo e he IsManifold (𝓡∂ (n + 1)) k C`; queries {'mathlib': 'q0466-mathlib', 'current': 'q0467-current', 'base': 'q0468-base'}.
  - `have key` at line 714: proposition `ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k ((atlasChart (n := n) hb hC hCo e x).symm ≫ₕ atlasChart (n := n) hb hC hCo e x') ((atlasChart (n := n) hb hC hCo e x).symm ≫ₕ atlasChart (n := n) hb hC hCo e x').source` searched as `d077-have-714-key-1-prop` with queries {'mathlib': 'q0469-mathlib', 'current': 'q0470-current', 'base': 'q0471-base'}; complete proof term `by unfold atlasChart split_ifs · exact contMDiffOn_collarChart_symm_trans_collarChart hb hC _ _ · exact contMDiffOn_collarChart_symm_trans_offRangeChart hb hbd hC hCo _ _ _ _ (hed _ _) · exact contMDiffOn_offRangeChart_symm_trans_collarChart hb hbd hC hCo _ _ _ (hes _ _) _ · exact contMDiffOn_offRangeChart_symm_trans_offRangeChart hCo _ _ _ (hes _ _) _ _ _ (hed _ _)` searched as `d077-have-714-key-1-term` with queries {'mathlib': 'q0472-mathlib', 'current': 'q0473-current', 'base': 'q0474-base'}.
  - `have hsymm` at line 726: proposition `((atlasChart (n := n) hb hC hCo e x).symm ≫ₕ atlasChart (n := n) hb hC hCo e x').symm = (atlasChart (n := n) hb hC hCo e x').symm ≫ₕ atlasChart hb hC hCo e x` searched as `d077-have-726-hsymm-2-prop` with queries {'mathlib': 'q0475-mathlib', 'current': 'q0476-current', 'base': 'q0477-base'}; complete proof term `by rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]` searched as `d077-have-726-hsymm-2-term` with queries {'mathlib': 'q0478-mathlib', 'current': 'q0479-current', 'base': 'q0480-base'}.
  - `have hrefl` at line 730: proposition `OpenPartialHomeomorph.refl (EuclideanHalfSpace (n + 1)) ∈ IsManifold.maximalAtlas (𝓡∂ (n + 1)) k (EuclideanHalfSpace (n + 1))` searched as `d077-have-730-hrefl-3-prop` with queries {'mathlib': 'q0481-mathlib', 'current': 'q0482-current', 'base': 'q0483-base'}; complete proof term `(contDiffGroupoid k (𝓡∂ (n + 1))).id_mem_maximalAtlas` searched as `d077-have-730-hrefl-3-term` with queries {'mathlib': 'q0484-mathlib', 'current': 'q0485-current', 'base': 'q0486-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'k (implicit) : WithTop ℕ∞', 'F (implicit) : Type u_3', 'H (implicit) : Type u_4', 'I (implicit) : ModelWithCorners ℝ F H', 'hb (explicit) : TauCeti.IsBicollar f b', 'hbd (explicit) : IsLocalDiffeomorph ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))).prod (modelWithCornersSelf ℝ ℝ)) I k b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'hCo (explicit) : IsOpen (C \\ Set.range f)', 'e (explicit) : (x : ↑C) → ↑x ∉ Set.range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))', 'he (explicit) : ∀ (x : ↑C) (hx : ↑x ∉ Set.range f), ↑x ∈ (e x hx).source', 'hed (explicit) : ∀ (x : ↑C) (hx : ↑x ∉ Set.range f),   ContMDiffOn I (modelWithCornersEuclideanHalfSpace (n + 1)) k (↑(e x hx)) (e x hx).source', 'hes (explicit) : ∀ (x : ↑C) (hx : ↑x ∉ Set.range f),   ContMDiffOn (modelWithCornersEuclideanHalfSpace (n + 1)) I k (↑(e x hx).symm) (e x hx).target']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N', 'NormedAddCommGroup F', 'NormedSpace ℝ F', 'TopologicalSpace H', 'ChartedSpace H M', 'IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) k N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 31 lines (limit 50).

## 78. `contMDiff_subtypeVal_sideChartedSpaceOfCharts`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:738–768`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M} {k : WithTop ℕ∞}
  {F : Type u_3} {H : Type u_4} [inst_3 : NormedAddCommGroup F] [inst_4 : NormedSpace ℝ F] [inst_5 : TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [inst_6 : ChartedSpace H M]
  [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) k N] (hb : TauCeti.IsBicollar f b),
  ContMDiff ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))).prod (modelWithCornersSelf ℝ ℝ)) I k b →
    ∀ (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (hCo : IsOpen (C \ Set.range f))
      (e : (x : ↑C) → ↑x ∉ Set.range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
      (he : ∀ (x : ↑C) (hx : ↑x ∉ Set.range f), ↑x ∈ (e x hx).source),
      (∀ (x : ↑C) (hx : ↑x ∉ Set.range f),
          ContMDiffOn (modelWithCornersEuclideanHalfSpace (n + 1)) I k (↑(e x hx).symm) (e x hx).target) →
        ContMDiff (modelWithCornersEuclideanHalfSpace (n + 1)) I k Subtype.val
```
Lean binder metadata: 25 total, 17 non-instance, 8 instance.
- Q1 checked — full-Mathlib searches for ['contMDiff_subtypeVal_sideChartedSpaceOfCharts', 'sideChartedSpaceOfCharts', 'sideChartedSpace', 'OpenPartialHomeomorph', 'ContMDiff']; hits and commands are in `reuse-final-local.log` §78. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['contMDiff_subtypeVal_sideChartedSpaceOfCharts', 'sideChartedSpaceOfCharts', 'sideChartedSpace', 'OpenPartialHomeomorph', 'ContMDiff'], plus open-PR queries. Nonzero open-PR hits: {'sideChartedSpaceOfCharts': [70406], 'sideChartedSpace': [70406, 70405], 'OpenPartialHomeomorph': [75479, 58901, 73138, 72559, 75307, 74907, 72405, 72922, 70371, 46346, 74319, 65980, 70711, 73668, 70405, 74159, 74588, 69990, 73819, 70406, 65969, 64868, 69595], 'ContMDiff': [75307, 75678, 75322, 74476, 70711, 69141, 74116, 73713, 72026, 75650, 74040, 74077, 70404, 70691, 74434, 74160, 69595, 75627, 74157, 72023, 73524, 73226, 73438, 75414, 74324, 73613, 73558, 73431, 75877, 47310, 74663, 38736, 64885, 74037, 70406, 73005, 74573, 55038, 75714, 46346, 64855, 38919, 70405, 71416, 74068, 73306, 74159, 72891, 75391, 69421]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 31-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 3/3 `have`s; 5 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d078-goal`: `letI := sideChartedSpaceOfCharts (n := n) hb hC hCo e he ContMDiff (𝓡∂ (n + 1)) I k (Subtype.val : C → M)`; queries {'mathlib': 'q0487-mathlib', 'current': 'q0488-current', 'base': 'q0489-base'}.
  - `have hc` at line 748, inferred proposition; complete proof term `(atlasChart (n := n) hb hC hCo e c).map_source (mem_atlasChart_source hb hC hCo e he c)` searched as `d078-have-748-hc-1-term` with queries {'mathlib': 'q0490-mathlib', 'current': 'q0491-current', 'base': 'q0492-base'}.
  - `have key` at line 749: proposition `ContMDiffAt (𝓡∂ (n + 1)) I k (fun z ↦ ((atlasChart (n := n) hb hC hCo e c).symm z : M)) (atlasChart hb hC hCo e c c)` searched as `d078-have-749-key-2-prop` with queries {'mathlib': 'q0493-mathlib', 'current': 'q0494-current', 'base': 'q0495-base'}; complete proof term `by revert hc unfold atlasChart split_ifs · intro hc refine (contMDiffAt_collarChart_symm_coe hbd _ ((mem_collarChart_target_iff hb hC _).mp hc)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_) simp only [collarChart_symm_apply, coe_collarPiece] · intro hc have hzt := mem_target_of_mem_offRangeChart_target hCo c _ (e c _) hc refine ((hes c _).contMDiffAt ((e c _).open_target.mem_nhds hzt)).congr_of_eventuallyEq (Filter.eventually_of_mem ((OpenPartialHomeomorph.open_target _).mem_nhds hc) fun z hz ↦ ?_) exact coe_offRangeChart_symm_apply_of_mem_target hCo c _ (e c _) hz` searched as `d078-have-749-key-2-term` with queries {'mathlib': 'q0496-mathlib', 'current': 'q0497-current', 'base': 'q0498-base'}.
  - `have hzt` at line 761, inferred proposition; complete proof term `mem_target_of_mem_offRangeChart_target hCo c _ (e c _) hc` searched as `d078-have-761-hzt-3-term` with queries {'mathlib': 'q0499-mathlib', 'current': 'q0500-current', 'base': 'q0501-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'k (implicit) : WithTop ℕ∞', 'F (implicit) : Type u_3', 'H (implicit) : Type u_4', 'I (implicit) : ModelWithCorners ℝ F H', 'hb (explicit) : TauCeti.IsBicollar f b', 'hbd (explicit) : ContMDiff ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))).prod (modelWithCornersSelf ℝ ℝ)) I k b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'hCo (explicit) : IsOpen (C \\ Set.range f)', 'e (explicit) : (x : ↑C) → ↑x ∉ Set.range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))', 'he (explicit) : ∀ (x : ↑C) (hx : ↑x ∉ Set.range f), ↑x ∈ (e x hx).source', 'hes (explicit) : ∀ (x : ↑C) (hx : ↑x ∉ Set.range f),   ContMDiffOn (modelWithCornersEuclideanHalfSpace (n + 1)) I k (↑(e x hx).symm) (e x hx).target']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N', 'NormedAddCommGroup F', 'NormedSpace ℝ F', 'TopologicalSpace H', 'ChartedSpace H M', 'IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) k N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 31 lines (limit 50).

## 79. `contMDiffOn_sideOffRangeChart`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:776–784`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} [inst : TopologicalSpace M] {C : Set M} {k : WithTop ℕ∞}
  [inst_1 : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (n + 1)))) k M] (x : ↑C),
  ContMDiffOn (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (modelWithCornersEuclideanHalfSpace (n + 1)) k
    (↑(TauCeti.IsBicollar.sideOffRangeChart✝ x)) (TauCeti.IsBicollar.sideOffRangeChart✝ x).source
```
Lean binder metadata: 8 total, 5 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['contMDiffOn_sideOffRangeChart', 'contMDiffOn', 'sideOffRangeChart', 'OpenPartialHomeomorph']; hits and commands are in `reuse-final-local.log` §79. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['contMDiffOn_sideOffRangeChart', 'contMDiffOn', 'sideOffRangeChart', 'OpenPartialHomeomorph'], plus open-PR queries. Nonzero open-PR hits: {'contMDiffOn': [70711, 75307, 74476, 74245, 75577, 73189, 70406, 72498, 62642, 74037, 64868, 64842, 64915, 75252, 74335, 72026, 74040, 68988, 70404, 69595, 73226, 70405, 72333, 70691, 65980], 'OpenPartialHomeomorph': [75479, 58901, 73138, 72559, 75307, 74907, 72405, 72922, 70371, 46346, 74319, 65980, 70711, 73668, 70405, 74159, 74588, 69990, 73819, 70406, 65969, 64868, 69595]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 9-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d079-goal`: `ContMDiffOn (𝓡 (n + 1)) (𝓡∂ (n + 1)) k (sideOffRangeChart (n := n) x) (sideOffRangeChart (n := n) x).source`; queries {'mathlib': 'q0502-mathlib', 'current': 'q0503-current', 'base': 'q0504-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'C (implicit) : Set M', 'k (implicit) : WithTop ℕ∞', 'x (explicit) : ↑C']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M', 'IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (n + 1)))) k M']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 9 lines (limit 50).

## 80. `contMDiffOn_sideOffRangeChart_symm`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:786–795`; private; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} [inst : TopologicalSpace M] {C : Set M} {k : WithTop ℕ∞}
  [inst_1 : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (n + 1)))) k M] (x : ↑C),
  ContMDiffOn (modelWithCornersEuclideanHalfSpace (n + 1)) (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (n + 1)))) k
    (↑(TauCeti.IsBicollar.sideOffRangeChart✝ x).symm) (TauCeti.IsBicollar.sideOffRangeChart✝ x).target
```
Lean binder metadata: 8 total, 5 non-instance, 3 instance.
- Q1 checked — full-Mathlib searches for ['contMDiffOn_sideOffRangeChart_symm', 'contMDiffOn', 'sideOffRangeChart', 'OpenPartialHomeomorph']; hits and commands are in `reuse-final-local.log` §80. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['contMDiffOn_sideOffRangeChart_symm', 'contMDiffOn', 'sideOffRangeChart', 'OpenPartialHomeomorph'], plus open-PR queries. Nonzero open-PR hits: {'contMDiffOn': [70711, 75307, 74476, 74245, 75577, 73189, 70406, 72498, 62642, 74037, 64868, 64842, 64915, 75252, 74335, 72026, 74040, 68988, 70404, 69595, 73226, 70405, 72333, 70691, 65980], 'OpenPartialHomeomorph': [75479, 58901, 73138, 72559, 75307, 74907, 72405, 72922, 70371, 46346, 74319, 65980, 70711, 73668, 70405, 74159, 74588, 69990, 73819, 70406, 65969, 64868, 69595]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 10-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d080-goal`: `ContMDiffOn (𝓡∂ (n + 1)) (𝓡 (n + 1)) k (sideOffRangeChart (n := n) x).symm (sideOffRangeChart (n := n) x).target`; queries {'mathlib': 'q0505-mathlib', 'current': 'q0506-current', 'base': 'q0507-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'C (implicit) : Set M', 'k (implicit) : WithTop ℕ∞', 'x (explicit) : ↑C']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M', 'IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (n + 1)))) k M']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 10 lines (limit 50).

## 81. `isManifold_sideChartedSpace`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:802–810`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M} {k : WithTop ℕ∞}
  [inst_3 : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (n + 1)))) k M]
  [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) k N] (hb : TauCeti.IsBicollar f b),
  IsLocalDiffeomorph ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))).prod (modelWithCornersSelf ℝ ℝ))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (n + 1)))) k b →
    ∀ (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (hCo : IsOpen (C \ Set.range f)),
      IsManifold (modelWithCornersEuclideanHalfSpace (n + 1)) k ↑C
```
Lean binder metadata: 17 total, 11 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['isManifold_sideChartedSpace', 'sideChartedSpace', 'IsLocalDiffeomorph', 'sideChartedSpaceOfCharts']; hits and commands are in `reuse-final-local.log` §81. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['isManifold_sideChartedSpace', 'sideChartedSpace', 'IsLocalDiffeomorph', 'sideChartedSpaceOfCharts'], plus open-PR queries. Nonzero open-PR hits: {'isManifold_sideChartedSpace': [70406], 'sideChartedSpace': [70406, 70405], 'IsLocalDiffeomorph': [74573, 69595, 70405, 73226, 66794, 70406, 59996, 38919, 38736, 73220, 73189, 70404, 72026, 72891, 68988], 'sideChartedSpaceOfCharts': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 9-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d081-goal`: `letI := hb.sideChartedSpace (n := n) hC hCo IsManifold (𝓡∂ (n + 1)) k C`; queries {'mathlib': 'q0508-mathlib', 'current': 'q0509-current', 'base': 'q0510-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'k (implicit) : WithTop ℕ∞', 'hb (explicit) : TauCeti.IsBicollar f b', 'hbd (explicit) : IsLocalDiffeomorph ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))).prod (modelWithCornersSelf ℝ ℝ))   (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (n + 1)))) k b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'hCo (explicit) : IsOpen (C \\ Set.range f)']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N', 'ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M', 'IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (n + 1)))) k M', 'IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) k N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 9 lines (limit 50).

## 82. `contMDiff_subtypeVal_sideChartedSpace`

`TauCeti/Geometry/Manifold/Boundary/BicollarSide.lean:814–823`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ {n : ℕ} {M : Type u_1} {N : Type u_2} [inst : TopologicalSpace M] [inst_1 : TopologicalSpace N]
  [inst_2 : ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {f : N → M} {b : N × ℝ → M} {C : Set M} {k : WithTop ℕ∞}
  [inst_3 : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (n + 1)))) k M]
  [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) k N] (hb : TauCeti.IsBicollar f b),
  ContMDiff ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))).prod (modelWithCornersSelf ℝ ℝ))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (n + 1)))) k b →
    ∀ (hC : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0) (hCo : IsOpen (C \ Set.range f)),
      ContMDiff (modelWithCornersEuclideanHalfSpace (n + 1)) (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (n + 1)))) k
        Subtype.val
```
Lean binder metadata: 17 total, 11 non-instance, 6 instance.
- Q1 checked — full-Mathlib searches for ['contMDiff_subtypeVal_sideChartedSpace', 'sideChartedSpace', 'sideChartedSpaceOfCharts', 'sideOffRangeChart', 'ContMDiff']; hits and commands are in `reuse-final-local.log` §82. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['contMDiff_subtypeVal_sideChartedSpace', 'sideChartedSpace', 'sideChartedSpaceOfCharts', 'sideOffRangeChart', 'ContMDiff'], plus open-PR queries. Nonzero open-PR hits: {'contMDiff_subtypeVal_sideChartedSpace': [70406], 'sideChartedSpace': [70406, 70405], 'sideChartedSpaceOfCharts': [70406], 'ContMDiff': [75307, 75678, 75322, 74476, 70711, 69141, 74116, 73713, 72026, 75650, 74040, 74077, 70404, 70691, 74434, 74160, 69595, 75627, 74157, 72023, 73524, 73226, 73438, 75414, 74324, 73613, 73558, 73431, 75877, 47310, 74663, 38736, 64885, 74037, 70406, 73005, 74573, 55038, 75714, 46346, 64855, 38919, 70405, 71416, 74068, 73306, 74159, 72891, 75391, 69421]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse checked — the 10-line declaration qualifies under the conservative >5-line rule. Extracted and searched 1/1 goal and 0/0 `have`s; 1 complete-expression items are mapped below to `subgoal-searches.log` / `.json`.
  - Goal `d082-goal`: `letI := hb.sideChartedSpace (n := n) hC hCo ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) k (Subtype.val : C → M)`; queries {'mathlib': 'q0511-mathlib', 'current': 'q0512-current', 'base': 'q0513-base'}.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (implicit) : ℕ', 'M (implicit) : Type u_1', 'N (implicit) : Type u_2', 'f (implicit) : N → M', 'b (implicit) : N × ℝ → M', 'C (implicit) : Set M', 'k (implicit) : WithTop ℕ∞', 'hb (explicit) : TauCeti.IsBicollar f b', 'hbd (explicit) : ContMDiff ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))).prod (modelWithCornersSelf ℝ ℝ))   (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (n + 1)))) k b', "hC (explicit) : b ⁻¹' C = Set.univ ×ˢ Set.Ici 0", 'hCo (explicit) : IsOpen (C \\ Set.range f)']; instance binder types reviewed from Lean local declarations: ['TopologicalSpace M', 'TopologicalSpace N', 'ChartedSpace (EuclideanSpace ℝ (Fin n)) N', 'ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M', 'IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (n + 1)))) k M', 'IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) k N']. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 10 lines (limit 50).

## 83. `euclideanHalfSpaceBoundaryProj_collarDiffeomorph`

`TauCeti/Geometry/Manifold/Boundary/Collar/Basic.lean:275–279`; public; first-line-unchanged body edit: `false`.

Statement and all binders reviewed:

```lean
∀ (n : ℕ) {k : WithTop ℕ∞} (p : EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1),
  (TauCeti.euclideanHalfSpaceBoundaryProj n) ↑((TauCeti.EuclideanHalfSpace.collarDiffeomorph n) p) = p.1
```
Lean binder metadata: 3 total, 3 non-instance, 0 instance.
- Q1 checked — full-Mathlib searches for ['euclideanHalfSpaceBoundaryProj_collarDiffeomorph', 'euclideanHalfSpaceBoundaryProj', 'collarDiffeomorph']; hits and commands are in `reuse-final-local.log` §83. No direct replacement was found.
- Q2 checked — current Tau Ceti and exact-base searches for ['euclideanHalfSpaceBoundaryProj_collarDiffeomorph', 'euclideanHalfSpaceBoundaryProj', 'collarDiffeomorph'], plus open-PR queries. Nonzero open-PR hits: {'euclideanHalfSpaceBoundaryProj_collarDiffeomorph': [70406], 'euclideanHalfSpaceBoundaryProj': [70406], 'collarDiffeomorph': [70406]}. No competing canonical declaration was found.
- Rule 30 goal/`have` reuse: not applicable — recomputed declaration span 5 ≤ 5 lines; declaration-specific Q1/Q2 searches above still apply.
- Q3 declined — non-instance binders reviewed from Lean local declarations: ['n (explicit) : ℕ', 'k (implicit) : WithTop ℕ∞', 'p (explicit) : EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1']; instance binder types reviewed from Lean local declarations: none. Parameters appearing in displayed objects are needed to state the declaration; every other retained mathematical or typeclass hypothesis is declined here rather than asserted necessary without a checked counterexample.
- Q4 checked — the elaborated type and complete binder metadata above include every inherited section instance/binder; no unused automatically included section variable was reported under warning-as-error compilation. No attribute is parsed as an instance.
- Q5 checked — recomputed declaration span 5 lines (limit 50).
