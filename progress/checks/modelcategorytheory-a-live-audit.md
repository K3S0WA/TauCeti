# Roadmap A — live ownership and prerequisite audit

Public read-only API evidence was gathered at 2026-12-20T20:14:15.502948+00:00. No PR, issue, comment or push was made
by this audit. Implementation scans use current `tauceti/main`
`c56d11703a4ecee25d7a6158511799381da786a6`, the pinned Mathlib
`59eeb892afd065d2c2235b764388c2ea2f47e00b`, and canonical TauCetiRoadmap
`7aa8c96fd2d4e625cdb91f1330aeb7e5a8cebf71` read directly from Git blobs.

## Intention evidence

Exact public GitHub searches for open issues labelled `intention` containing `ModelCategoryTheory`,
`AccessibleLimits`, `WeakFactorizationSystems`, or `ModelCategories` each returned exactly one
issue: TauCetiRoadmap#7256, assigned to K3S0WA. Its exact body was retrieved separately. It is
this programme's ownership record, not a collision with another worker. AL §7.1.3 is outside that
claim and retains the required scope note in the existing queue and legacy receipt records.

## Open upstream PR evidence and its limits

All 14 pages of the public open-PR listing were retrieved: **1,321 distinct open PRs**, including
their public titles, bodies, heads and states. Searching those titles/bodies for the exact roadmap
member names found only #63040 explicitly claiming ModelCategoryTheory §2.1.1–§2.1.2. A separate
file-level check found the essential #59133 dependency despite its unrelated current title.

Actual public `/files` endpoints were read for the ten overlapping or plausible PRs below. This is
a title/body scan plus candidate-specific file inspection, **not a claim that all 1,321 PR diffs
were re-reviewed**. Before starting any selected target, upstream, exact declarations, live PRs
and Intentions must be checked again. A title that does not mention its dependencies is not enough.

| PR | Current title and observed head | Relevant actual changed files |
|---|---|---|
| #63040 | feat: define Quillen adjunctions and prove their basic closure properties<br>`54d9c065e3226fc4cc60248571f1b9e342a422e4` | `TauCeti/AlgebraicTopology/ModelCategory/Quillen.lean` |
| #59133 | feat: construct Ω-spectra functorially by stabilization cells<br>`1ace9c7a7bc28a7ad3fe4353c531f35575b966ac` | `TauCeti/CategoryTheory/MorphismProperty/IsSmall.lean`; `TauCeti/CategoryTheory/Presentable/SmallObjectArgument.lean` |
| #12588 | feat(CategoryTheory/Presentable): prove `preorder_of_cofiltered`<br>`572a58a9d8cfc6464627cbe0b6010304e734e699` | `TauCeti/CategoryTheory/Presentable/Cofiltered.lean` |
| #63822 | feat: compare bounded-below and unbounded right derived functors<br>`196444885326b1d593a7ee636f34f27a94290cc8` | No matching ModelCategory/Presentable/SmallObject/MorphismProperty/Inserter/DoubleCategory path. |
| #63788 | feat: compare bounded-below derived functors across exact squares<br>`bb420f97a47d9d65547658305cd41919a7e5a07e` | No matching ModelCategory/Presentable/SmallObject/MorphismProperty/Inserter/DoubleCategory path. |
| #63807 | feat: make bounded-below derived functors scalar-linear<br>`c383a7f064e084360f03f5ac41e204687ebf8aed` | No matching ModelCategory/Presentable/SmallObject/MorphismProperty/Inserter/DoubleCategory path. |
| #59127 | feat: compute projective cell levels and compare level fibrant replacements of spectra<br>`1188f521e4156eb104b8320eec3b19558b640522` | `TauCeti/CategoryTheory/MorphismProperty/LiftingProperty.lean` |
| #59149 | feat: characterize positive projective cofibrations of sphere modules<br>`433288c53c842dc4a2dd5f6f69359de734494d49` | `TauCeti/CategoryTheory/MorphismProperty/Colimits.lean`; `TauCeti/CategoryTheory/MorphismProperty/IsSmall.lean` |
| #59157 | feat: prove projective lifting for simplicial actions via cotensors<br>`a7d13c1bd40a10386dfbe43f5266a35c62201e3e` | No matching ModelCategory/Presentable/SmallObject/MorphismProperty/Inserter/DoubleCategory path. |
| #50147 | feat: Hochschild cohomology of comodules computes the derived functors of invariants<br>`fd125f8d50c65b90c08452efc0d55168d4091b60` | No matching ModelCategory/Presentable/SmallObject/MorphismProperty/Inserter/DoubleCategory path. |

#59133 remains open at `1ace9c7a7bc28a7ad3fe4353c531f35575b966ac` and actually adds
`TauCeti/CategoryTheory/Presentable/SmallObjectArgument.lean`. Its Ω-spectra title does not remove
that dependency. Smith and the excluded WFS §2.1-dependent publication chain retain their blocker.
#63040 is the older public Quillen branch and remains untouched. No changed public branch is made
by this inventory.

## Direct source checks and corrections

The canonical source is the three README files in merge order, not `Suggested.lean`, whose text
says it is not exhaustive. All 122 labels were parsed with exact source line spans and all
multiline `Needs` paragraphs joined without losing their content. Section-level
`### Dependencies` blocks are preserved in every row; absent target-local `Needs` paragraphs are
reported as absent. The three README contents are byte-identical between the older checkout and
fresh `origin/main`, although the checkout itself was detached from and behind that ref. The
authoritative extraction therefore reads `origin/main` explicitly.

The current `programme` working tree is not an upstream declaration inventory: it contains many
unpublished local proofs. Coverage was checked against the `tauceti/main` revision instead, and
old local evidence was kept separately. The current public libraries contain all of these eight
labelled targets, so no duplicate work is queued:

- AccessibleLimits §1.1.1 — Tau Ceti `ObjectProperty/CardinalInd.lean`, #59460;
- AccessibleLimits §2.1.1 — pinned Mathlib `CategoryTheory/Inserter/Accessible.lean:56–78`;
- AccessibleLimits §2.1.2 — the same module's `exists_Δ_of_pentagon` at lines 1072–1170;
- AccessibleLimits §7.1.1 — Tau Ceti `Presentable/LocallyPresentable.lean:55`;
- AccessibleLimits §7.1.2 — Tau Ceti `Presentable/AdjointFunctorTheorems.lean:77,133`;
- AccessibleLimits §7.1.4 — pinned Mathlib `CategoryTheory/Presentable/Presheaf.lean:82–102`;
- WeakFactorizationSystems §1.1.2 — Tau Ceti `MorphismProperty/LiftingProperty.lean:93–113`;
- ModelCategories §4.1.4 — Tau Ceti `AlgebraicTopology/ModelCategory/Recognition.lean:131`,
  merged #61541.

Mathlib's inserter module explicitly calls itself active WIP: §2.1.1 and the pentagon lemma have
implementations, while finality and accessibility are remaining TODOs. §2.1.3 is consequently
honest open work with available public inputs; §2.1.4 still waits on that proof. The module's
introductory overview was not used as evidence that the TODOs had been solved.

## Resulting planning discipline

The validated queue has 31 AccessibleLimits, 32 WeakFactorizationSystems and 59 ModelCategories
rows. States are 10 ready, 70 waiting and 8 taken by others/currently supplied, plus 34 distinct
local-evidence statement-checked targets. Ready is conditional on the mandatory fresh pre-start
check. Locally checked but unmerged prerequisites are not treated as permission to stack new work.
WFS §5.2.1 is supplied by the already checked AWFS accessibility definition, not fresh proof work.
The independent ready list in member-merge order is:

1. AccessibleLimits §2.1.3 and §2.1.6;
2. WeakFactorizationSystems §1.1.3 and §1.2.1;
3. ModelCategories §1.2.2, §2.3.1, §3.1.1, §3.2.1, §3.3.1 and §4.3.1.

No Roadmap B work is to follow the active GT1.2.01 run. No statement-checked target's giant receipt
bundle is reopened or thinned; no Smith package is started; and no declaration or proof is claimed
merely from this scheduling audit. Exact source statements, dependencies and assessment reasons
are in `modelcategorytheory-a-inventory.md`; all retained legacy details are in
`modelcategorytheory-a-legacy-extract.md`.
