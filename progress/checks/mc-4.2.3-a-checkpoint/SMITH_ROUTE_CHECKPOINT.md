# MC 4.2.3 Direction A: verified Smith-route checkpoint

## Status and exact revision

This is a substantial verified prerequisite checkpoint, **not a proof of the full Simpson
Theorem 9.9.7**. The missing input is Proposition 9.9.3, and ultimately Corollary 8.7.7's
filtered small-subcomplex presentation of a cell complex. No conditional construction is
presented as the unrestricted pseudo-generating model theorem.

- Worktree: `verify-transfinite-projective`, branch `pr/pseudo-generating-model`.
- Allocated base: `6f70fd1947ce2c1362e5d619283a45923d0f8ede`.
- Final head: `1c9217ea0dc79b46ca99d3ed4d7aefe9b9e3db12`.
- Clean TauCeti-only diff: seven files, +1254/-27. Every new file is below 1250 lines and
  every conservative declaration span is at most 50 lines.

## What is proved

### PG data and predicate

`TauCeti/AlgebraicTopology/ModelCategory/PseudoGenerating.lean` defines the exact named
`PseudoGeneratingData` and `pseudoGeneratingWeakEquivalences`, with public introduction,
elimination, and existential-equivalence APIs. `PseudoGeneratingData.ofInjective` uses identity
horizontal maps and `rlp_le_pseudoGeneratingWeakEquivalences` proves `I.rlp ≤ W`.

### Simpson Lemma 8.7.8

`CategoryTheory/Presentable/NaturalPresentation.lean` constructs the triple index
`NaturalColimitMapIndex`. It is `κ`-filtered, source and target are final, and the public
`exists_naturalColimitPresentation` returns the natural transformation and its pointwise
compatibility with the given map between colimits.

### Filtered closure and right-lifting presentations

`FilteredClosure.lean` proves that, for `SharplyLT κ₁ κ₂`, every `<κ₂` subset of a `κ₂`-filtered
poset has a `κ₁`-filtered `<κ₂` superset closed under a prescribed endomap.

`FilteredSubsetPresentation.lean` constructs the final index of closed bounded filtered subsets,
its `ColimitPresentation`, and proves stage `κ₂`-presentability from stage presentability of the
input presentation.

`FilteredLifting.lean` defines `LiftingSquare` and `LiftRefinement`. The public lemmas
`exists_liftRefinement_of_lift_above` and `exists_liftRefinement` construct coherent diagonals;
`nextLiftRefinement` handles all lifting squares at a common stage. For the explicit hypothesis

```
hSq : ∀ j, HasCardinalLT (LiftingSquare I (p.diag.obj j)) κ₂
```

the closed-subset index is `κ₂`-filtered, `rlp_closedPresentation` proves every stage has
`I.rlp`, and `isCardinalPresentable_rlp_closedPresentation` proves stage presentability when
the input stages are presentable. Thus the categorical/refinement core of Lemma 9.9.1 is proved.
The source theorem's cardinal arithmetic deriving `hSq` from its `2^μ < κ` hypotheses is not
claimed as a separate theorem here; `hSq` is kept explicit rather than hidden or discharged by
an unproved general hom-set bound.

### From Proposition 9.9.3 to Smith

`SolutionSetCondition.lean` adds
`solutionSetConditionAt_of_exists_filtered_colimitPresentation`. Its input is exactly that
every `W`-map has a small `κ`-filtered `ColimitPresentation` whose stages are `κ`-presentable
arrows in `W`, and every `I`-arrow is `κ`-presentable. It chooses a small family covering all
presentable `W`-arrows up to isomorphism. Presentability factors a square through a stage, and
the stage's representing isomorphism gives the required two factorization morphisms. This is
proved directly, without assuming accessibility of the full subcategory of `W`.

`Smith.lean` now exposes the actual choices made by Smith's construction:

- `smithGenerator`, `smithGenerator_isSmall`, `smithGenerator_le`, and
  `isDenseBetween_smithGenerator`;
- `smithRecognizedModel`;
- weak-equivalence, cofibration, fibration, trivial-cofibration (both generator and infimum
  forms), and trivial-fibration equalities;
- `isCombinatorialModel_smithRecognizedModel` for the displayed `I` and `smithGenerator`.

Consequently the only outstanding Smith-route input is the Proposition 9.9.3 presentation.

## Ordinary-import nonvacuity

`.ultramath/smy2m99m1/m1/PseudoGeneratingConsumer.lean` imports the ordinary library modules and
checks the PG, filtered-lifting, solution-set, named-model, and combinatorial APIs. It constructs
the nonempty singleton `Type w` generator `𝟙 PEmpty`. Since this arrow is an isomorphism, its
right-lifting class is `⊤`, its generated cofibrations are the isomorphisms, and the associated
pseudo-generating class is `⊤`. A one-map solution set gives a concrete
`typePseudoGeneratingSmithModel` with all class and combinatorial equalities. The separate
nonidentity arrow `PEmpty ⟶ PUnit` has named PG data and an intro/elim consumer. A concrete
`typeIdentityGeneratorNonempty` witnesses nonemptiness. Every printed axiom report contains only
`propext`, `Classical.choice`, and `Quot.sound`.

## Exact remaining mathematical blocker

The proof of Proposition 9.9.3 starts with a PG square whose horizontal maps lie in
`transfiniteCompositions (pushouts K)`. Applying Lemma 8.7.8 and the right-lifting refinement
requires those two horizontal maps to be presented as filtered colimits of presentable cell
complexes. The allocated base has no explicit category of cell-complex inclusions, no general
small-subcomplex cutoff/filteredness theorem, and no Corollary 8.7.7. The independent P1/P1a
checkpoints in the other worktree do not prove that theorem and were not copied or stacked here.

The precise missing statement needed by the new solution-set theorem is: for every PG weak
equivalence `f`, a small `κ`-filtered `ColimitPresentation p` of `Arrow.mk f` such that every
`(p.diag.obj j).hom` is a PG weak equivalence and every `p.diag.obj j` is `κ`-presentable. Once
that statement is available, the proved theorem yields `SolutionSetConditionAt W I`, and the
named Smith generator/model/class equalities above complete Direction A. Until then, the
unrestricted PGM model theorem remains unproved; the cofibrant-source conditions on `I` and `K`
and the PG cellular hypotheses have not been silently dropped from that statement.

## Checks run on the final clean head

All Lean/Lake commands used `tauceti.py --repo` on the absolute worktree. Disk space was checked
before every build/replay and stayed about 19 GiB.

- Named `lake build --wfail` for all seven modules: PASS, 2782 jobs.
- Warning-fatal exact-source replay of all seven files: PASS.
- Ordinary-import consumer warning-fatal replay and forbidden-axiom scan: PASS.
- Actual TauCetiTools `long_lines.py` on all seven sources and the consumer: PASS.
- Exact-base `lake lint -- --base 6f70fd1947…`: PASS; seven modules, 320 source declarations,
  48 documentation checks, 13 environment linters, no findings.
- Native `LocalAxioms`: seven modules, 323 compiled declarations, zero violations.
- Compiled-artifact focused `isModule`: all seven modules opt into the module system.
- Conservative declaration spans: maxima 22, 41, 32, 50, 39, 17, and 31 lines respectively.
- `git diff --check`, clean-status check, TauCeti-only scope check, and forbidden-construct scan:
  PASS.

Logs are in `.ultramath/smy2m99m1/m1/checks/`; `final-state.log` records the exact head and
source hashes. The earlier naming failure is retained in `scoped-lint.log`, and the earlier
75/52-line declaration-span failures are retained in `declaration-spans.log`. No full verifier,
push, PR, issue, or comment was run. Public #66090/#66097 remain packaging blockers; no
submission branch was prepared.
