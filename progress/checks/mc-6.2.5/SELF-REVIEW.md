# MC §6.2.5 iterative whole-branch self-review

Candidate: `4c65f6b562f5237b39c30cb596b1f92db31c9ce6`.
Base: `a9bd1025b3d11cf379d0083f94408e05590bc306`.

## Review rounds actually performed

* **Initial wiring:** `review-initial.log` at the exact base had an empty `## Files` inventory, as
  required for a wiring check; it was not used as candidate evidence.
* **Round 1 (`a4610f7d83e`):** three changed files. Definitional-unfolding sites needed local
  explanations; long-step notices and main-result notices were inspected. Added the explanations.
* **Round 2 (`b102fbb10e6`):** moved two of those comments to the exact `change` lines.
* **Round 3 (`4b73cabf657`):** no remaining silent-unfolding lead. Read all three whole files for
  correctness, reuse, scope, attribution, API, generality, placement, naming, documentation, proof
  quality, and the quality pass. Later declaration-span measurement found the 59-line restriction
  proof, which had not been a script lead.
* **Round 4 (`d00b314f685`):** factored restricted cofibrancy into `isCofibrant_whiskerLeft`,
  replayed it, and reran the full focused gate. The main proof is exactly 50 lines. All remaining
  script leads are dispositioned as main-result/API observations or harmless shared boilerplate.
  The combined diff was reviewed again with no unresolved defect.
* **Round 5 (`4c65f6b562f`):** the judge identified an unsupported “exactly when” in the
  `isCofibrant_whiskerLeft` docstring. Replaced it with the proved one-way preservation claim,
  leaving the statement and proof unchanged. Re-ran the complete focused gate and whole-branch
  review; the only script-output changes are the one-line file/declaration shifts.

`review-round1.log`, `review-round2.log`, `review-round3.log`, `review-round4.log`, and
`review-round5.log` (also `review-final.log`) record the actual candidate-specific file inventories. Script output was treated as leads, never as verdicts.

## Criterion-by-criterion inspection

### Correctness

Inspected every changed signature against MC §6.2.5. The terminal theorem is an iff whose right side
is `WeakEquivalence (c.ι.app t)`, not an isomorphism. Final restriction preserves the exact
`IsHomotopyColimitCocone` predicate and its diagram localizations, with the required left-Quillen
cofibrant replacement. The projection theorem has the literal composite
`(Cocone.precompose η).obj (c.whisker pr)`, both directions, independent index universes, and no
terminal-object or right-adjoint hypothesis on either factor. The generic Kan composition theorem
uses the homotopy-Kan Hom bijection, not an ordinary-colimit proposition.

The accepted §6.2.4 pointwise theorem supplies the canonical Kan witness for the projection proof;
it was not reproved. `Final.colimitIso`, `colimit.pre_desc`, terminal-colimit isomorphisms, and
`Localization.liftNatIso` supply the categorical comparisons. The Type-0 terminal selection is
nonidentity and has an explicit adjunction. No vacuous predicate, extra assumption, or unproved
restricted-cofibrancy assertion remains.

### Reuse and duplication

Read `reuse-initial.log` and `reuse-candidate.log`, covering every new declaration's key expression,
every long proof's goal and local `have`, private variants, final/terminal comma APIs, and duals.
No located replacement duplicates a new declaration. The generic terminal theorem replaces a
would-be accessible alias, which was removed. The localized-constant iso is used by its
characteristic compatibility theorem, not exposed as an isolated renaming. No private
`AccessibleDiagram*` sibling or Consumer/Checks module was introduced. Open-PR searching was
declined under the explicit no-PR-activity boundary, not reported as performed.

### Scope and attribution

Only MC §6.2.5 and its immediate generic prerequisites are changed: final/terminal derived colimits,
localized Kan/colimit composition, and the accessible projective corollaries. No GT row, GT3.2.14,
§3.3, TauCetiRoadmap#285, other roadmap target, coordinator record, script, lakefile, pin, or
`.github` file was touched. Module documentation names ModelCategories §6.2.5 and preserves the
existing Cisinski/Lurie references. The new arguments directly use the named accepted APIs, so no
additional copied formalization or uncredited source is present.

### Public interface and generality

The public surface is eight declarations: the generic terminal criterion, restricted cofibrancy,
generic final restriction, localized-constant iso, its compatibility equation, generic Kan/colimit
composition, and two accessible corollaries. The accessible terminal alias and separate Quillen
helper were removed as unnecessary API. There is no new homotopy-colimit predicate or compatibility
shim. Bodies are not exposed merely to prove equations; the compatibility theorem characterizes
the new iso for downstream users. Local `adj.whiskerLeft` is a one-use implementation instance,
not a duplicate public theorem.

Independent `J`/`J'` universes and arbitrary localization functors are retained. Unnecessary
colimit-shape assumptions are omitted where the homotopy-Kan API does not need them. The projection
uses the actual comma-based pointwise criterion rather than inventing an equivalence to `J'`; the
formal argument does not claim that `CostructuredArrow pr j` is just `J'`.

### Placement and imports

Generic replacement/final-restriction results are in `DerivedColimits.lean`; generic localized
constant/Kan composition is in `HomotopyKanExtensions.lean`; accessible projection and final
corollaries are in `AccessibleDiagram.lean` beside the accepted pointwise criterion. No sibling
was created to evade organization. `HomotopyColimits` is publicly imported for the new public
API, and `Limits.Final` is a private proof import. Actual direct importers were recomputed after
all edits.

### Naming and documentation

Names describe conclusions: terminal `..._iff_weakEquivalence_app_of_isTerminal`, final
`..._whisker_of_isRightAdjoint`, `isCofibrant_whiskerLeft`, `homotopyConstRestrictionIso`, the
compatibility equation, generic composition, and `..._prodFst_iff`. Existing Quillen/Localization
and accessible-projective naming conventions are retained. Every new public declaration has a
docstring stating its claim and relevant hypotheses. Module docstrings mention the added material
without roadmap status, publication narrative, or stronger claims about projection comma categories.
The restricted-cofibrancy docstring now states only the proved forward implication; it does not
assert a converse characterization of left-Quillen restriction.

### Proof quality

All three changed sources were replayed with `-DwarningAsError=true`, and all changed modules and
actual direct importers build with `--wfail`. Proofs use the accepted replacement and localization
APIs, ordinary colimit equations, naturality, and Hom bijections. Every `change`, `eqToIso`, and
full-unfolding normalization has a local explanation. No `sorry`, custom axiom, `native_decide`,
heartbeat override, or exposed workaround was added. The one over-50 proof was factored into the
reusable cofibrancy lemma; current maximum declaration span is 50.

### Quality pass

`QUALITY.md` gives fresh Q1–Q5 for all eight declarations and the local instance/proof terms,
including every hypothesis and instance argument. Retained hypotheses are explicitly `declined`
where no checked counterexample is supplied. `Consumers.lean` and `LocalizationConsumers.lean`
provide nonidentity Type-0 and independent-universe/localization consumers with only the allowed
axioms. Public axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.

## Remaining issues

No unresolved defect was found in the final complete pass. Verification was focused, not a
full-library build or full verifier. Open-PR reuse searching was declined under the task boundary;
full current TauCeti and pinned Mathlib were searched instead. The full transitive CI audit is not
claimed.
