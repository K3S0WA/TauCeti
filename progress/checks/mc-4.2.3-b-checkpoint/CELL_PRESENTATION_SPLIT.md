# MC 4.2.3 direct-generator checkpoint and prerequisite split

## Outcome and exact revision

The full Simpson Theorem 9.9.7 is **not proved or claimed**. The verified direct-generator/API
slice is at head `20eca379e6bc190c05441019b706fded7e6f6cfe`, on branch
`al/pseudo-generating-model`, from the exact allocated base
`6f70fd1947ce2c1362e5d619283a45923d0f8ede`. The diff is TauCeti-only, +716/-0 lines in five
new files; the worktree is clean.

Files in `verify-transfinite-projective-alt`:

- `TauCeti/CategoryTheory/MorphismProperty/TransfiniteComposition.lean`
- `TauCeti/AlgebraicTopology/ModelCategory/PseudoGenerating.lean`
- `TauCeti/AlgebraicTopology/ModelCategory/PseudoGeneratingModel.lean`
- `TauCeti/AlgebraicTopology/ModelCategory/PseudoGeneratingGenerator.lean`
- `TauCeti/AlgebraicTopology/ModelCategory/PseudoGeneratingType.lean`

The ordinary-import consumer is
`repo/.ultramath/smy2m99m1/m2/PseudoGeneratingConsumer.lean`.

## What is proved

- `PseudoGeneratingData` exposes the target arrow, square, `I.rlp` proof, and both cellular
  horizontal proofs. `PseudoGeneratingData.mem` and `.exists_square` are public intro/elim APIs.
- `pseudoGeneratingWeakEquivalences` is exactly `Nonempty` of those data.
- `PseudoGeneratingData.ofRLP` uses identity horizontal maps, and
  `rlp_le_pseudoGeneratingWeakEquivalences` proves `I.rlp ≤ W`.
- `id_mem_transfiniteCompositions` proves that identities are length-zero transfinite composites
  in every universe, with no stability premise on the original class.
- `DirectGeneratorData` records a small `J`, `I.rlp ≤ W`, `J ≤ I.rlp.llp ⊓ W`, and
  `J.rlp.llp = I.rlp.llp ⊓ W`. `directGeneratorModel` is a named model construction from those
  data. Named lemmas identify weak equivalences, cofibrations, fibrations, trivial cofibrations,
  and trivial fibrations. `isCombinatorialModel_directGeneratorModel` gives the canonical
  `IsCombinatorialModel C I J`.
- `presentableWeakEquivalenceObjects` has public intro/elim API. The chosen
  `smallPresentableWeakEquivalenceObjects` is small and covers every presentable weak equivalence
  up to isomorphism. `SimpsonGeneratorData` packages the cofibrant replacement and subsequent
  factorization. The resulting `simpsonTrivialCofibrationGenerators` are small, have cofibrant
  sources, and satisfy `simpsonTrivialCofibrationGenerators_le : J ≤ I.rlp.llp ⊓ W`.
- `simpsonTrivialCofibrationGenerators_llp_rlp_le` proves Simpson Lemma 9.9.2,
  `J.rlp.llp ≤ I.rlp.llp ⊓ W`, directly from PGM3/PGM5/PGM6 and small-object saturation. No
  solution-set or density argument is used. Only the reverse cellular inclusion remains.
- The conditional recognition package is explicitly documented as the packaging step only. It
  does not assert the existence of direct-generator data and is not the full PGM theorem.
- `PseudoGeneratingType` is a named, nonempty `Type w` example. Its generator is the singleton
  family containing `𝟙 PEmpty`. This different nonempty example is used because Mathlib's
  small-object construction uses pushouts of coproducts of generators, whereas Simpson's PG
  horizontals use only transfinite composites of pushouts of the generators themselves. The file
  proves `I.rlp = ⊤`, `I.rlp.llp = isomorphisms`, and `W = ⊤`; checks both cofibrant-source
  conditions, `K ≤ I.rlp.llp`, and PGM3--PGM6; constructs direct-generator data, a named model,
  all class equalities, and `IsCombinatorialModel`. `emptyToUnitArrow : PEmpty ⟶ PUnit` is the
  separate concrete nonidentity arrow, with named PG data and an intro/elim check.
  `typeIdentityGeneratorNonempty` witnesses nonemptiness. The file also proves finite
  presentability of the identity arrow on `PEmpty`, chooses a concrete `N1` representative by the
  coverage theorem, and exhibits `typeSimpsonGeneratorNonempty` in Simpson's `J`.

No functorial-factorization or accessibility premise was added to the PG predicate, the model
packaging, or any claimed PGM result. The standalone `N1` construction is parametrized by its
chosen regular cardinal and the corresponding cardinal-accessibility instance, which a complete
proof must obtain from local presentability when choosing that cardinal. No PGM hypothesis is
hidden in a parallel class, and no small-object WFS theorem is cited as a cell-presentation
theorem.

## Exact mathematical blocker

The proof cannot currently get past Simpson Corollary 8.7.7. The local library has the class
`transfiniteCompositions (pushouts K)` and small-object factorization, but it has no explicit
category of cell-complex inclusions, no cutoff operation, and no theorem that the `κ`-small
subcomplexes of a cell complex form a `κ`-filtered category whose colimit is the original complex.
Those are the objects used in the successor and limit induction in Simpson Theorem 8.7.6, not
merely missing convenience lemmas.

Two attempted replacements do not close this gap:

1. Mathlib's `llp_rlp_of_hasSmallObjectArgument` describes retracts of transfinite composites of
   pushouts of **coproducts** of `I`. It neither produces the required presentations by
   `κ`-presentable cell complexes nor identifies these with Simpson's `cell(I)` without further
   work.
2. `Limits.exists_eq_isColimitMap_of_preservesColimit_coyoneda` is a genuine natural presentation
   of a map between filtered colimits, with final projections. Its index is only `IsFiltered`, not
   `IsCardinalFiltered κ`. An ordinary filtered category need not be `κ`-filtered, so this theorem
   cannot be substituted for Simpson Lemma 8.7.8.
   `IsFiltered.SmallFilteredIntermediate` likewise supplies ordinary small filtered factorization,
   not a final exhaustion by `κ`-small `κ`-filtered subcategories.

Consequently Proposition 9.9.3 (every PG weak equivalence is a `κ`-filtered colimit of weak
equivalences between `κ`-presentable objects) is unavailable. In Theorem 9.9.4's successor case,
this is exactly what factors the attaching arrow `wₙ : Uₙ ⟶ Vₙ` in `I` through a member of the
small presentable weak-equivalence family `N1`. Without that factorization, the required pushout
`Zₙ = Zₙ₋₁ ∪_A C` cannot be constructed, so the cellular induction has no verified successor step.
This is the precise failing proof state mathematically: after the inductive trivial cofibration
`X ⟶ Zₙ₋₁` and weak equivalence `Zₙ₋₁ ⟶ Y` are obtained, the goal is a square from `wₙ` to a
member of `N1`, compatible with `Zₙ₋₁ ⟶ Y`; none of the checked library results supplies it.

## Independent prerequisite split

### P1. Explicit cell complexes and filtered small-subcomplex presentations

Canonical home: `TauCeti/CategoryTheory/SmallObject/CellPresentation.lean` (split further by
cutoffs and filteredness if needed).

- Package a cell presentation over `TransfiniteCompositionOfShape`, including its well-ordered
  diagram, colimit cocone, successor pushout data, and continuity at limits.
- Define inclusions of presentations (initial-segment/order embeddings, object maps, naturality,
  and compatibility with cell attachments), cutoffs, and `κ`-small presentations.
- Prove Simpson Lemmas 8.7.1--8.7.5 for extension, composition, compatibility, and colimits of
  inclusions.
- Prove Theorem 8.7.6: the category of `κ`-small subcomplex inclusions is `κ`-filtered and its
  colimit is the given presentation. The successor case must stabilize attaching maps; the limit
  case must handle both bounded cells and cofinal sequences of cardinality `< κ`.
- Derive Corollary 8.7.7 as a named theorem producing a `κ`-filtered colimit presentation of every
  arrow in `transfiniteCompositions (pushouts I)` by `κ`-presentable cell complexes of length
  `< κ`.

This is independent of model categories and is the first prerequisite to land.

### P2. Cardinal natural approximation of maps between filtered colimits

**Independently proved by direction A**, at commit
`35c039d59427e8553c3af168e881c6d21da0a694`, in
`TauCeti/CategoryTheory/Presentable/NaturalPresentation.lean` (264 lines). The public
`exists_naturalColimitPresentation` provides a `κ`-filtered index, final source and target
projections, and the natural transformation with its pointwise compatibility equation. The proof
uses exactly `IsCardinalPresentable.exists_hom_of_isColimit` and
`IsCardinalPresentable.exists_eq_of_isColimit`. This file was inspected but was not copied or
stacked into direction B; it remains an independent prerequisite to land before either route.

### P3. Filtered exhaustion preserving right lifting

Canonical home: `TauCeti/CategoryTheory/MorphismProperty/FilteredOrthogonality.lean`.

- Given a `κ`-filtered presentation of `f ∈ I.rlp` by arrows between `κ`-presentable objects,
  construct Simpson's refinement function `t(i)` handling all lifting squares from generators.
- Package small filtered subcategories closed under `t`, prove their exhaustion is final, and
  show the colimit over each such subcategory remains in `I.rlp`.
- Derive Lemma 9.9.1 with the `μ < λ < κ`, generator-size, presentability, and `2^μ < κ` scopes
  explicit; do not leave cardinal bounds implicit.

P3 uses P2 and the small-filtered-exhaustion argument. Its transfinite-closure combinatorics is
also independently proved by direction A at `ab0fedb81ab6f8bcb11bb13786ffbbdadbd73868` in
`TauCeti/CategoryTheory/Presentable/FilteredClosure.lean`: every `<κ` subset of a `κ`-filtered
poset has a `λ`-filtered `<κ` superset closed under a prescribed `t`, given `SharplyLT λ κ`.
The right-lifting refinement and final exhaustion still need to be assembled; that independent
prerequisite is not copied or stacked here either.

### P4. Simpson's direct generator and cellular induction

Canonical home: `TauCeti/AlgebraicTopology/ModelCategory/PseudoGeneratingGenerator.lean`.

- **Done here:** choose a small `N1` covering all presentable weak equivalences up to isomorphism,
  construct cofibrant replacements and the small-object factorizations defining `J`, prove
  `J ≤ I.rlp.llp ⊓ W` using two-out-of-three, and prove Lemma 9.9.2's forward saturation.
- **Remaining:** combine P1--P3 to prove Proposition 9.9.3, then formalize the transfinite `Zₙ`
  construction, including the `N1` factorization at successors and continuity at limits. Prove
  the retract step and the reverse inclusion `I.rlp.llp ⊓ W ≤ J.rlp.llp`.
- Feed the resulting equality and the checked forward inclusion into `DirectGeneratorData`, then
  apply the already checked `directGeneratorModel` and
  `isCombinatorialModel_directGeneratorModel`, then expose the unconditional PGM theorem with
  exactly the allocated hypotheses and both cofibrant-source conditions.

Dependency order: P1 + P2 + P3, then Proposition 9.9.3, then the remaining cellular induction in
P4, then the checked packaging. The current 716-line slice leaves 2,284 lines under the target
cap. P1 itself requires a new cell-inclusion/cutoff development and a delicate transfinite
induction; the right-lifting assembly in P3 and the cellular induction in P4 are additional work.
Submitting all of this as though it were already below 3,000 lines would be unsupported, so no
oversized or weakened completion is claimed.

## Checks actually run

All Lean/Lake commands used `tauceti.py --repo` on the absolute worktree. Disk space was checked
before every build/replay and remained about 17 GiB (never below 10 GiB).

- Named `lake build --wfail` for all five modules: PASS.
- Warning-fatal (`-DwarningAsError=true`) replay of every source file: PASS.
- Ordinary-import consumer warning-fatal replay: PASS; PG intro/elim, `I.rlp ≤ W`, named model,
  all class equalities, combinatorial certificate, nonidentity arrow, nonempty generator,
  presentable-representative coverage, the generator inclusion, and its forward saturation.
- Consumer `#print axioms`: every printed result depends only on
  `propext`, `Classical.choice`, and `Quot.sound`.
- Actual `long_lines.py` on all five files and the consumer: PASS.
- Exact-base `lake lint -- --base 6f70fd1947ce2c1362e5d619283a45923d0f8ede`: PASS after one
  naming repair; 5 modules, 148 declarations, no findings. The initial failed log, intermediate
  passing log, and final log are retained in `checks/`.
- Native `LocalAxioms`: 5 modules, 148 declarations, 0 violations.
- Focused compiled-artifact `isModule`: all 5 modules opt into the module system.
- Declaration spans: maxima 8, 14, 22, 16, and 15 lines respectively (all below 50).
- `git diff --check`: PASS; no `sorry`, new axioms, `native_decide`, metaprogramming, or
  `set_option` in the new TauCeti sources.

No full verifier, push, PR, issue, or comment was run. Public #66090/#66097 remain packaging
blockers as stated in the preflight; no submission branch was prepared.
