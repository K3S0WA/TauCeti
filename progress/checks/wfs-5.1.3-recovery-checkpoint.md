# WFS §5.1.3 recovery checkpoint

## Accepted supporting evidence, not full-target acceptance

The report in `wfs-5.1.3-source-audit.md` was checked and accepted as a source/component audit only.
Its exact [component consumer output](wfs-5.1.3-counit-consumer.log) was independently replayed
with source SHA-256 `0819a9d5c77d21fddcbbbfa0b8cf15d84b2f42f3a638fa593499a659869d86c2` and
consumer SHA-256 `6a525d80b114dfa0be51427df62a86e26770430eb1d4478170ba67e94df52011`.
Five counit/right_counit/expanded-lift declarations compile with only `propext`,
`Classical.choice` and `Quot.sound`, using only canonical `AlgebraicUnderlying`, never the bad
older prefix. The binary comparison is correctly `Δ_g : L(R g) ⟶ R(L g)`, with
`Δ_g.left = δ_g.right` and `Δ_g.right = μ_g.left`. The expanded counit lift really is `μ_g.left`.
This does not prove `GeneralCoherent_ofCoalgebraArrow`, `CoherentSelf_compOperation`, either
vertical category, either StrictDoubleCategory, or either StrictDoubleFunctor.

The audit explicitly caught the coordinator's mistaken right-component
`change multiplicationLeft A g = (A.Δ.app g).left`, which must instead be `.right`, proved by
`A.Δ_right`. It also rejects a bare `Cell p q l r := Hom A l r`, because that discards p and q;
cells must fix those boundaries and their proposition proof obligations. Operation identities in
particular require an inverse/reconstruction roundtrip, not a `change` falsely asserting that
reconstruction is definitionally the identity operation.

## Previously undocumented failed-prefix evidence

The older 744-line postfix in `AlgebraicCoalgebraDouble.lean` was not a verified coherent prefix.
Direct current pinned checks found errors already at its firstFactor_copoint_lift and then in
cofreeComparison/coherentSquareAt, cofreeHom and generalCoherent. Iterations changing association,
particular projections and transparency did not solve all of them. Four failing logs are preserved:
[01](wfs-5.1.3-coordinator-check-01.log), [02](wfs-5.1.3-coordinator-check-02.log),
[03](wfs-5.1.3-coordinator-check-03.log), and [04](wfs-5.1.3-coordinator-check-04.log).
The first reassociation-only repair did succeed locally, and the new first projected identity is a
useful lead, but these isolated local facts do not validate the whole prefix or the final composite.
The prefix was never admitted into canonical `TauCeti/`, and no old proof receipt was rewritten as
a passing receipt for that code.

A separate alg-side candidate reported `isCoherent_compOperation` and reconstruction through
`compAlgebra`, with code and an empty focused compile log. That is genuine candidate evidence from
m3, pending coordinator inspection/ordinary downstream audits. It contains the full operation,
precomposition/naturality and multiplication-square identities, not just `IsCoherent` existence.
This does not discharge coalgebra operation coherence, strict double structures, or source-fidelity.
The usual older algebra `isCoherent_ofAlgebra` API remains distinct from coalgebra `CoherentSelf`
and `GeneralCoherent`; no automatic cross-identification is used.

The coalgebra cell/pasting/double-assembly is another substantial but still conditional candidate.
It now fixes actual boundary data in `CoalgebraArrow.Cell`, has a justified fixed-boundary
Subsingleton, and has reported compiling definitions for hComp, vId, vComp, and double-category
assembly. Its `verticalCategoryOf`/`doubleCategoryOf` take explicit missing proof inputs (composition
coherence, reconstruction and inverse facts). Those are helper arguments to be supplied by completed
proofs, not new AWFS assumptions and not proof certificates by themselves. The remaining crucial
algebraic reconstruction `∀ o h, ofCoalgebraArrow A (ofLiftOperation A o h) = o` is not filled by
admitting `change` to identity; it requires the operation roundtrip being developed separately.

## Execution status and boundary

The deliberate eight-direction run was selected after repeated failed launches returned eight-slot
configurations, all of which were stopped before using any results. Its source-audit direction is
the one accepted ancillary result above, not a full proof certificate. It is separate from a
malformed short semantic launch, which was stopped without using any of its results.

MC §1.1.3 is separately complete in canonical code and passing scoped verification, with a passing
three-file/535-line receipt (17 declarations, zero violations). WFS §5.1.3 remains in recovery: the
single pointwise self-coherence goal must be generalized to the quantified condition in Claude's
outline, the older cofree prefix must really compile, and BOTH full structured vertical categories,
BOTH strict double categories, BOTH forgetful strict functors and all cell/pasting/computation
laws remain required. No additional WFS, choice, accessibility, cardinal or local-presentability
hypothesis may be added to close them. Raw member proposals and opened verifier outcomes are not
auto-accepted as source-fidelity, a complete double category, or external CI.
