# Direction A: coproduct-saturation finalization review

## Deliverable and result

`CoproductSaturation.lean` is a standalone, direct-replacement candidate for the current main
module. It elaborates successfully with pinned Lean 4.37.0. **No mathematical statement or proof
architecture was changed.** In particular, the main theorem header and all three imports are
byte-identical to the input, and no hypothesis was added, removed, or made implicit.

The public API now consists of exactly:
- `CategoryTheory.MorphismProperty.colimMap_mem_of_isIso_of_ne`;
- `CategoryTheory.MorphismProperty.isStableUnderCoproducts_of_isStableUnderTransfiniteComposition`.

The chain implementation remains present and is exercised by the main theorem, but is private.
This removes opaque implementation-only definitions from the downstream API rather than adding
speculative public introduction/elimination lemmas for objects that consumers should not use.

## Exact changes from the input

1. Kept the main theorem name, universe levels, signature, body, imports, `module` header, and
   `public section` structure unchanged.
2. Made every declaration inside `CoproductChain` private: three definitions, seven lemmas, and
   three continuity instances. The reusable one-summand pushout lemma and the main theorem remain
   public. Full `#check` output confirms that no private instance leaks into either public type.
3. Renamed only implementation details whose old names did not identify their role or conclusion:
   - `step` -> `summandStage`;
   - `step_of_lt` -> `summandStage_of_lt`;
   - `step_of_not_lt` -> `summandStage_of_not_lt`;
   - `family` -> `summandChains`;
   - `chain_mem` -> `map_bot_top_mem`.
4. Replaced proof-step docstrings with result documentation. The public one-summand lemma now
   explicitly records both colimit-existence hypotheses and cobase-change stability. The main
   docstring records `w`-small coproducts and transfinite composition. Private endpoint docs now
   record both closure hypotheses.
5. Wrapped lines affected by the longer names. No line exceeds 100 characters.
6. Changed proof scripts only by the renamings above and formatting. The monotone-step/family
   construction, eventually-constant continuity argument, successor pushout, and endpoint-isomorphism
   proof are unchanged. The two necessary `change` commands retain their specific adjacent comments.

`polished.diff` is the complete unified diff against the current main file.

## Full main signature

```lean
CategoryTheory.MorphismProperty.isStableUnderCoproducts_of_isStableUnderTransfiniteComposition
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
    (K : MorphismProperty C) [K.IsStableUnderCobaseChange]
    [IsStableUnderTransfiniteComposition.{w} K] :
    IsStableUnderCoproducts.{w} K
```

The machine-printed full signatures for both public declarations are in `verification.log`.
They match the baseline in `original-elaboration.log`.

## Mathematical and statement/source review

The five proof steps are faithful to coproduct closure:
1. For a natural transformation of discrete diagrams, changing one component and leaving all
   others isomorphic exhibits the induced colimit map as a pushout of the chosen component.
2. A well-order on the index type gives a `WithTop` chain. The `i`-th summand switches from source
   to target precisely at the successor of `i`; every other summand has an identity transition.
3. At a limit `m`, each summand is eventually constant: after `succ i` when `i < m`, and from
   bottom otherwise. Mathlib's eventually-constant colimit theorem gives continuity. Evaluation
   jointly reflects colimits and `colim` preserves them.
4. Transfinite-composition stability therefore gives the bottom-to-top map.
5. Natural isomorphisms identify the bottom/top colimits with the two coproducts and the chain map
   with `Sigma.map`.

This also covers empty and finite index types; no nonzero-cardinality assumption is hidden.
The explicit well-ordering accounts for `Classical.choice`, not an additional axiom.

Roadmap comparison: ModelCategoryTheory/ModelCategories README §4.2.2 assumes exactly stability
of the relevant class under pushouts and transfinite composition. This theorem supplies its needed
coproduct closure without adding accessibility, retracts, smallness, two-out-of-three, or a solution
set condition. `HasCoproducts.{w} C` is the existing global existence input; local presentability
supplies it in the Smith application. The old manual partial-coproduct chain was not restored.
The Lean signature in Suggested.lean contains no separate coproduct hypothesis, and this candidate
adds none.

Sources consulted directly in the supplied primary-source texts: Beke Theorem 1.7 (the recognition
statement) and Lemmas 1.8--1.9 (the density/small-`J` consumer), and HTT A.2.6.10 together with
A.1.2.2 on weak saturation. No density, small-`J`, accessibility, or model-structure argument is
duplicated here. HTT's stronger accessibility assumption is not used.

## Axioms, elaboration, and mechanical checks

Commands run from the main checkout (without rebuilding it):

```text
python3 .skill/tauceti-contribute/scripts/tauceti.py lake env lean \
  .ultramath/smxrn12e9/m2/CoproductSaturation.lean
python3 .skill/tauceti-contribute/scripts/tauceti.py lake env lean \
  .ultramath/smxrn12e9/m2/Verification.lean
```

Toolchain: `Lean 4.37.0`, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`.
The first command exited 0 with empty output (`elaboration.log`). The second exited 0 and printed
full signatures, the axiom audits, and checked a concrete example (`verification.log`).

`#print axioms` for the main theorem, the public one-summand lemma, and the private `sigmaMap_mem`
reported exactly `[propext, Classical.choice, Quot.sound]` in every case. The main theorem's axiom
closure therefore checks the entire private chain construction transitively.

`source-audit.log` records: no line over 100 characters; no `sorry`, new `axiom`, `native_decide`,
`set_option`, `meta`, `unsafe`, or `import all`; exactly two `change` commands, both explained;
exactly two public declaration headers; theorem-header/import identity with the input; and all
declaration spans at most 35 physical lines (hence all proofs are below 50 lines).

## Quality pass

- Q1 Mathlib duplicates: **checked** — searched `CategoryTheory/MorphismProperty`,
  `SmallObject/Basic`, `TransfiniteCompositionLifting`, `IsCardinalForSmallObjectArgument`, and
  `Limits/Constructions/EventuallyConstant`. The nearby small-object results invoke coproduct
  stability to prove closure of `llp/rlp`; none proves this implication or the one-summand pushout.
- Q2 Tau Ceti duplicates: **declined** — searched all Tau Ceti files, supplied recovery worktrees,
  and every committed local branch/remote ref (`local-ref-search.log`); only the input/recovery
  copies and the old rejected manual chain were found. A remote open-PR scan was not performed under
  this run's no-PR-operation constraint.
- Q3 Hypotheses: **declined** — no signature hypothesis changed. Cobase change is necessary: in the
  diamond poset, identities plus `bottom -> a` are transfinite-composition closed, but coproduct
  with `id_b` gives `b -> top`, outside the class; the same example violates the one-summand lemma.
  Transfinite closure is necessary: in `Set`, the pushout closure of `1 -> 2` is cobase-change stable,
  but the coproduct of two copies adds two points and is not a single pushout of `1 -> 2`.
  `Category` and the two `HasColimit` arguments are needed to state their declarations. Dropping
  global `HasCoproducts` is explicitly declined: no counterexample or local-existence proof was
  certified, and this proof uses mixed coproducts at every chain stage. Internal well-order/successor
  hypotheses support the unchanged well-ordered formulation; speculative generalizations (for
  example the private `PartialOrder` helper to `Preorder`) were declined as unnecessary API churn.
- Q4 Section variables: **checked** — pinned elaboration emitted no unused-section-variable warning;
  full public signatures were inspected, including the absence of leaked private instances.
- Q5 Proofs of at most 50 lines: **checked** — the longest declaration span is 35 physical lines;
  no long-proof exception is needed.

## Non-vacuity and remaining limitations

`Verification.lean` applies the main theorem to isomorphisms in `Type` and elaborates successfully.
Every private definition has a concrete downstream witness through `map_bot_top_mem`,
`sigmaMap_mem`, and the main theorem. The two Smith `Set` examples in the roadmap Checks are not
formalized in this prerequisite-only direction; they belong to Direction B and are not claimed here.

No full project build or PR-shaped verifier was run, as prohibited by the task. Only the standalone
candidate and its verification copy were elaborated. The global-`HasCoproducts` generalization and
remote open-PR duplicate scan remain the two explicit limitations above; neither affects the stated
Smith prerequisite under local presentability.
