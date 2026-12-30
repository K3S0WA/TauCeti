# Rule-30 search-hit review

HEAD `0a42e562c6f458c644c0e61842e3a7853f954bce`; base `66a97bea044698a243b69e14ccddb6eb0f52fe4e`.

This is the disposition pass over the actual hits in `subgoal-searches.json` / `.log`, not an additional name-based filter. The validator first established coverage of all 64 qualifying goals and all 88 source `have`s. There are 513 unique domain queries: 229 with hits and 284 without. Current TauCeti has hits for all 171 distinct complete expressions (as expected for the audited source), exact-base TauCeti for 53, and pinned Mathlib for 5.

## Hits outside the audited file

Both current and exact-base TauCeti have the same nine distinct complete expressions with hits outside the item's own file. Their dispositions are:

1. `FiniteDimensional ℝ E` — a typeclass proposition, not a competing geometric declaration. Its proof is already the existing `FiniteDimensional.of_fact_finrank_eq_succ n` through dot notation. The broad hits are binders and unrelated local instances.
2. `.of_fact_finrank_eq_succ n` — direct reuse of the existing constructor. Other occurrences confirm the canonical idiom; there is no separate statement to extract.
3. `IsManifold.of_le le_top` — direct reuse of the canonical library theorem. The hits use it for other manifolds and regularities; the local propositions have different models/carriers.
4. `hφ.continuous.comp (by fun_prop)` — the other hit is a lambda inside `Analysis/Calculus/ParametricIntegral/CompactSupport.lean:537`, not the proposition `Continuous (f φ r)` and not a replacement for `hfc`. The local term already uses `IsOpenEmbedding.continuous` and `Continuous.comp`.
5. `v.2 = 0` — bare second-component equalities in unrelated products and representations. None has this item's `S E × EuclideanHalfSpace 1` context, collar-chart premise, or proof via `ModelWithCorners.mem_boundary_euclideanHalfSpace_iff`; these are coincidental textual matches, not the same statement.
6. `⟨u, hu.symm⟩` — anonymous constructor syntax in unrelated witnesses. No hit supplies `(q.val.val : X) ∈ range (f φ r)` for this `q`; no named result can replace the local witness without adding a wrapper.
7. `Nontrivial E` — a typeclass proposition with many unrelated binders/instances. The proof already reuses `Module.nontrivial_of_finrank_eq_succ` with the available `Fact (finrank ℝ E = n + 1)` instance.
8. `Module.nontrivial_of_finrank_eq_succ (R := ℝ) (n := n) Fact.out` — the foreign hit at `Geometry/Manifold/ConnectedSum/Prime.lean:228` proves `Nontrivial F`, not this local `Nontrivial E`; it confirms direct use of the same canonical theorem rather than a duplicate declaration.
9. `by rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]` — the ClosedAnnulus/ClosedDisc hits are the same generic rewrite pattern for different chart expressions, and the Submersion hit uses it inside a different smoothness proof. The local equality is atlas-specific; it already directly reuses both generic `OpenPartialHomeomorph` equations, so there is no missing reusable declaration.

Exact-base hits in an audited file are earlier versions of that same declaration or its steps, not independent competing declarations. Current same-file chart-goal overlaps were inspected: entries 28, 29, 30 and 31 respectively assume a collar-piece representation, range membership, non-range membership, and an eventual neighborhood. They are the deliberate helper/case split, not interchangeable statements.

## Pinned-Mathlib hits

Only five distinct complete expressions have Mathlib hits:

1. `FiniteDimensional ℝ E` — generic typeclass occurrences; the canonical constructor is already reused.
2. `.of_fact_finrank_eq_succ n` — direct reuse of that constructor (Orientation and FiniteDimensional projection files use the same idiom).
3. `IsManifold.of_le le_top` — direct reuse of `IsManifold.of_le`.
4. `⟨u, hu.symm⟩` — unrelated anonymous witnesses in PowerSeries, Associated, and LocalizedModule; none has this range-membership type.
5. `Nontrivial E` — generic typeclass occurrences; the canonical finite-rank theorem is already reused.

No Mathlib hit matches the audited collar, chart, ball-exterior, boundary-sum, or range-interior propositions/proof terms. In particular, `IsLocalDiffeomorph.range_subset_interior` continues to use the located `IsLocalDiffeomorph.preimage_interior`; no second implementation was introduced.

## Required regression items

- Entry 28 has separate goal searches and all seven `have` IDs: `hv0`, `hqv`, `hqr`, `hformula`, `hvc`, `hpmap`, `hqmap`. `hv0` is marked inferred and its `range_normal_eq_zero …` proof term is searched. `hformula` has a complete `collarChart`/`collarDiffeomorph` proposition search. `hvc` has both its equality proposition and its `injective_range …` proof-term search.
- Entry 22 has its goal and all nine `have`s, including the nested `hb` inside `hsurj`. Each explicit proposition and every proof term has separate full-text searches.

Disposition: no Lean change is indicated by these hits. Existing canonical lemmas are already used; coincidental generic syntax and statements with different contexts are not evidence for a new abstraction. The audit gap was evidentiary and is closed by exhaustive extraction, searches, and machine validation at the unchanged accepted HEAD.
