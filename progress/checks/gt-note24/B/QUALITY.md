# Quality pass — GT3.3.01

Scope: the 17 declarations added in
`TauCeti/Geometry/Manifold/SmoothEmbedding/Topology.lean` at committed head
`558e0263c3e747f515a50b18d3d1e89055f30889`.
The module adds no `private` declaration. The scoped attributes are checked as part of the two
consumer topology instances and the exact-base lint, but are not separate mathematical
declarations.

## Q1 — Mathlib duplicates: checked

`reuse-search.json` and `reuse-search.log` record 45 declaration-specific name and statement
queries over the pinned Mathlib `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, current Tau Ceti,
and exact-base Tau Ceti. The statement-specific queries have no Mathlib hit. The broad name
queries `def evalAt` and `theorem evalAt_apply` hit unrelated declarations for homotopies,
derivations, derivation bundles, and tactic code; they are not embedding-space declarations.

| Declaration | Q1 disposition |
|---|---|
| `toContMDiffMap_injective` | No Mathlib declaration for the existing bundled `TauCeti.SmoothEmbedding`; uses its public extensionality theorem. |
| `toContMDiffMap_inj` | No duplicate; this is the corresponding injectivity equivalence for the new carrier-specific theorem above. |
| `mem_range_toContMDiffMap_iff` | No Mathlib range characterization of this bundled type. The proof directly constructs the existing structure. |
| `toContMDiffMap_id` | No duplicate; it computes the existing `SmoothEmbedding.id` through its public application lemmas. |
| `contMDiffMap_id_mem_range_toContMDiffMap` | No duplicate; concrete identity range witness. |
| `weakWhitneyTopology` | Mathlib has no topology on this Tau Ceti structure. The definition is induction into Tau Ceti's manifold weak Whitney topology, not compact-open topology. |
| `isEmbedding_toContMDiffMap` | No duplicate; proved by Mathlib's generic `Function.Injective.isEmbedding_induced`. |
| `isInducing_toContMDiffMap` | No duplicate; obtained from the generic `Topology.IsEmbedding.isInducing`. |
| `continuous_toContMDiffMap` | No duplicate; obtained from the induced embedding. |
| `continuous_weakWhitney_iff` | No duplicate for this carrier; direct application of `Topology.IsInducing.continuous_iff`. |
| `tendsto_weakWhitney_iff` | No duplicate for this carrier; direct application of `Topology.IsInducing.tendsto_nhds_iff`. |
| `isOpen_weakWhitney_iff` | No duplicate; direct specialization of `isOpen_induced_iff`, supplied because the roadmap explicitly asks for induced-open-set API. |
| `nhds_eq_comap_toContMDiffMap` | No duplicate; direct specialization of `Topology.IsInducing.nhds_eq_comap`. |
| `continuous_eval_const` | No duplicate; composition with the existing manifold weak Whitney evaluation theorem. |
| `evalAt` | Name hits are unrelated. No continuous evaluation bundle exists for this structure. |
| `evalAt_apply` | Name hits are unrelated. Uses Mathlib's public `ContinuousMap.coe_mk`, not a restatement of another embedding lemma. |
| `t2Space_weakWhitney` | No duplicate; generic Hausdorff inheritance through the induced embedding. |

## Q2 — Tau Ceti duplicates, main and open PRs: checked with stated coverage

The exact-base searches found no declaration on `TauCeti.SmoothEmbedding` for any row. Hits are
existing APIs on different carriers, principally `Diffeomorph`, `ContMDiffSection`,
`RiemannianIsometry`, `SmoothForm`, test functions, and Hölder maps. In particular:

* `Diffeomorphism/Topology.lean` has the same induction formula and evaluation composition. It
  topologizes a different type and does not provide the embedding-space instance, membership
  characterization, open-set/neighbourhood API, or identity/open-inclusion instantiation.
* `VectorBundle/Section/ContMDiffMap.lean` has a similarly named range theorem, but its
  characterizing predicate is the vector-bundle graph equation, not
  `Manifold.IsSmoothEmbedding`.
* The many generic `evalAt` hits are different mathematical objects. No compatibility alias or
  second embedding type was introduced, and no proof block was copied from a sibling file.

For open PRs, the launch record identified #73524 and #74573 as unrelated. Fresh public API
searches for `SmoothEmbeddingWeakWhitney`, `SmoothEmbedding` with `weakWhitneyTopology`,
`mem_range_toContMDiffMap_iff`, and `nhds_eq_comap_toContMDiffMap` returned zero open-PR hits
(`open-pr-search.json`). Both launch-hit diffs were nevertheless downloaded from the public
upstream repository and searched with 29 distinctive declaration-name and statement queries;
`open-pr-diff-search.json` records no hits. The connected fork could not read those upstream PR
numbers, so no claim is based on its failed PR lookups. This is the stated scoped coverage, not
an exhaustive source-diff search of every open PR.

All 17 rows are therefore retained: none duplicates the searched current-main or covered
open-PR material. There are no private declarations to account for separately.

## Q3 — Hypotheses: checked

The full elaborated binders are recorded in `signatures-final.log`.

* The normed-field, normed-space, topological-space, charted-space, model, carrier, order,
  family, filter, point, and set binders are needed to form the corresponding statements.
* `[IsManifold I n N]` is required by the existing `SmoothEmbedding.id` constructor in the two
  identity declarations. It is also required, with `[IsManifold J n M]`, by
  `ContMDiffMap.manifoldWeakWhitneyTopology`.
* `[CompactSpace N]` is deliberately scoped to the intended compact-source instantiation, as in
  the existing diffeomorphism topology. It is not placed on the target `M`.
* Candidate ambient `[CompactSpace M]` and boundarylessness assumptions were **dropped**:
  neither is needed to define the induced topology or state the public API. The external open
  inclusion consumer elaborates without either assumption on `M`.
* `[T2Space M]` is retained only for the Hausdorff-inheritance theorem. The other premises allow
  non-Hausdorff charted spaces, and evaluation is the intended mechanism requiring target
  separation.
* The parameter-space topology and filter binders are needed for continuity and convergence.
  No theorem carries an additional compactness, finite-dimensionality, boundarylessness,
  second-countability, or nonempty hypothesis.

The final consumer specifically checks `[CompactSpace s]` for an open subtype `s`, with no
`CompactSpace M`, and checks the exact `n = ∞` topology instance.

## Q4 — Section variables: checked

`signatures-final.log` was inspected declaration by declaration. Identity declarations do not
capture the unused `F`, `G`, `J`, or `M` variables. Range/coercion declarations do not capture
compactness or manifold instances. Topology declarations carry exactly the compact-source and
manifold instances needed by their selected topology; the Hausdorff theorem alone adds
`[T2Space M]`. Warning-fatal source replay and the 13-linter exact-base environment pass found
no unused-argument issue. No private declaration captures hidden section variables.

## Q5 — Proofs of at most 50 lines: checked

`declaration-spans.log` gives all 17 changed declarations: the largest declaration span is 11
lines, and all proofs are direct terms or short tactic proofs. There is no long `def`/`instance`
proof obligation and no repeated multi-line proof block requiring a helper. The two external
native checkers have maximum declaration spans 50 and 24; the consumer, signature, and axiom
report files contain no named mathematical declaration requiring a proof-span entry.

The official long-line checker passed, and an independent character count found zero lines over
100 in the changed source and every final external Lean file.
