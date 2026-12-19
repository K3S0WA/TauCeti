# WFS §5.1.3: supplied recovery outline and verified current boundary

## Provenance

Claude (Luuk's assistant) supplied the outline directly in the ongoing programme. Recorded as external
guidance, not as an existing Lean proof or as a result of the exhausted `smxt8b2qm` run. The precise
unproved goal remains `(CoalgebraArrow.compOperation A f g).CoherentSelf`.

The cited official paper is [Bourke–Garner, *Algebraic weak factorisation systems I*](https://arxiv.org/pdf/1412.6559).
The PDF in `.scratch/bg-source/algebraic-wfs-I.pdf` has 46 pages. Section 2.7 contains the general
coherence condition (2.9) and fully-faithful operation reconstruction **Lemma 1**; §2.8 has binary
lifting composition (2.10), associativity/units, and the algebra double category and forgetful double
functor. The supplied message says “Lemma 2”; this is a source numbering difference, not a mathematical
discrepancy in the condition/formula being used. The paper explicitly says the lifting-operation
characterization also has a dual coalgebra form.

## Existing already-coded general coherence (do not recreate)

The old member's `TauCeti/CategoryTheory/MorphismProperty/AlgebraicCoalgebraDouble.lean` is a 744-line
draft with SHA-256 `a23f9999d4fcd32783a9365191419751bb97fb4b82905ae6770bf5f52c7a7d62`. Its last
section already defines:

- `coherentSquareAt`, with left `σ.left ≫ comultiplicationRight A g` and right `o.lift _ σ`;
- `GeneralCoherent`: every such lift followed by comultiplication equals the lift at that transformed
  square;
- `coherentSelf_of_general`, which specializes at `f` and `pointArrow A f`;
- `cofreeCounit`, `cofreeComparison`, and `cofreeHom`;
- `firstFactor_copoint_lift`, `coherentSquareAt_copoint`, `coherent_firstFactor_copoint`;
- `cofreeHom_copoint` and `cofreeHom_Δ`;
- `generalCoherent_ofCoalgebraArrow`, the actual canonical general-coherence proof using those squares
  and algebra/coalgebra naturality rather than section-map expansion.

These are precisely the strengthened invariant and canonical-operation parts of the supplied outline.
The remaining gap for that outline is specifically `GeneralCoherent A (compOperation A f g)` and its
specialization to the existing goal—not redefining the invariant or reproving canonical coherence.

## New proof work intended by the outline

For arbitrary f,g and a free-algebra square, set t to the first lift and w to the second. The two
projection facts to prove are:

1. The first composite square at the transformed square is the transformed first square of f.
   Its left component is associativity. Its right uses `g.hom ≫ w = t`, the first lift's left triangle.
2. The second composite square at the transformed square is g's transformed square. Its right is w.
   Its left reduces to f's general coherence equality, using the first projected-square fact.

The required composite equality then follows by applying g's general coherence and the second
projection equality. The proof must remain at lifting-operation level: no unfolding section maps,
no previous operation-reduction experiment, no full canonical-section expansion and no `eqToHom`/HEq
roulette. These are two induced arrow/square equalities plus existing coherence facts.

Once generalized coherence is independently compiled and checked, `coherentSelf_of_general` closes the
original named goal. `CoalgebraArrow.ofLiftOperation` then supplies the full composite vertical
coalgebra immediately. The wider target is not thereby secretly reduced to partial codata: vertical
units/associativity, cells/pasting/interchange, the strict double categories for coalgebras AND
algebras and their forgetful strict double functors still must be constructed and checked.

## Current status and restrictions

The original old formulation failures are retained, not restarted. This recovery is justified by a new
specific general-coherence approach supplied by Claude with source comparison. No candidate has yet
been accepted, no source is canonical and no full compilation receipt is claimed. There must be no new
WFS/local-presentability/accessibility/cardinal premise and no replacement of composite operation by
arbitrary structured lift. Preserve all operation reconstruction and ordinary/identity computations.

Exact fresh collision queries for AlgebraicCoalgebraDouble, CoherentSelf, coalgebra lifting and relevant
Intention text returned complete zero. Worker-lease substrings matching “algebraic” belonged only to
unrelated HigherHidaAndColemanTheory and MotivesAndAlgebraicCycles work, not this AWFS target. The
current upstream/API model-category bookkeeping from the prior target selection remains in its own
records; this recovery does not affect the finished MC receipts or immutable listed `pr/` branches.
