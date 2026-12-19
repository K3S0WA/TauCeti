# WFS 5.1.4 scoped reconstruction review

2026-12-19T16:30:10Z

## Scope, not recognition

**WFS 5.1.4 is not proved.** No canonical recognition file, PR-scoped receipt, PR, CI or upstream
approval follows from this archive. The existing §5.1.3 branches and receipts are untouched.

`smxudbpjw` ended after two independently reviewed scoped acceptances. Its m1 proves a backward AWFS
extension; m2 proves the coalgebra second-factor monad core. Neither individually proves recognition.
An accidental oversized continuation `smxuhyh7s` was stopped without using results. Its replacement
`smxui0kpc` has two Kimi members at 400 steps/720 minutes, on coalgebra distributivity and the induced
algebra composition round trip. Coalgebra Δ and induced algebra composition are both accepted; strict recognition transport remains open.

## Algebra reconstruction accepted

`AlgebraicProp4.lean` takes `RightMonad` and genuine associative/unital/cell-compatible vertical
composition over a fixed factorization and constructs `Composition.toAlgebraicWFS`, deriving δ, its
comonad laws, Δ, `Δ_point`, `Δ_copoint`, `Δ_μ`, and `Δ_δ`. It requires no first-factor comonad or AWFS
input, exposes fact/δ/Δ, and recovers exactly M.toMonad. The identity-left nonvacuity file builds this
input only from raw factorization, multiplication and actual composition laws, not supplied AWFS data.
The induced algebra composition is now accepted below. Original object-identity strict-monadic input
transport and the coalgebra comparison remain open.

Coordinator replay under pinned Lean 4.37, warnings fatal, compiled `AlgebraicClovenRight`, the
1,212-line main, nonvacuity and ordinary consumer/audit. Eight axiom lists are exactly propext,
Classical.choice and Quot.sound. Only three overlong proof lines were wrapped. Final hashes:

```text
d23088cd9cbf79f1bb910af866e2207794e887113fcf47167b8e87a1b569b250  AlgebraicProp4.lean
3739e9458b77874c94c5929980f03d7c039ed72ab4e31f3f75bc0161cc2ff2a3  AlgebraicProp4Nonvacuity.lean
d141e6e4623c1ab392860c4ec3c8ed8b629697d81926242edd0ad9dba1fb07f3  Prop4Consumer.lean
ae8e10ed2dae139f123cd1c8f1d101f7d8854df0124931d836f66bd335e7f11f  Prop4Audit.lean
```

## Coalgebra monad core accepted

`AlgebraicCoalgebraProp4.lean` supplies raw `FactorizationComonad`, exact-arrow full coalgebras/cells,
and genuine associative/unital/cell-compatible vertical composition. From those data it obtains the
second-factor monad by cofree transposition, proving μ's naturality, both units and associativity.
`CoalgebraProp4Consumer.lean` adapts the accepted forward coalgebra structure and specializes it to
Type 0; no arbitrary AWFS supplies the central construction.

The new `AlgebraicCoalgebraProp4Distributivity.lean` closes the former central-delta gap and extends
this monad core to a genuine AWFS with all four distributivity equations and both recovery equations.
Its coalgebra comparison and original strict-comonadic transport remain separate, open work.

The coordinator replay rebuilt the seven byte-identical §5.1.3 prerequisites, main and ordinary
consumer, then corrected only namespace/line formatting and reran them. Twelve axiom lists are exactly
the three allowed foundational axioms. Final hashes:

```text
7e040cd52e737e93241e43ac4b7c4a8cf62b1f88c83daf3d764423dac369b544  AlgebraicCoalgebraProp4.lean
9135a949179425d6ba741bc980c3b4400e793b1b52192fdf523848a53b4545e6  CoalgebraProp4Consumer.lean
3eb735635ccfb058d3b8a78fd0f1a99ed0ae3ad004674629afbe6cd4b2c4ca16  CoalgebraProp4Audit.lean
```

## Conditional Prop5 and carrier helpers

`AlgebraCarrierIso.lean` proves conjugation along carrier isomorphisms preserves full EM algebra unit
and associativity, with the induced algebra iso and map transport. `MonadicIdentityConnectedData.lean`
turns raw identity/horizontal/target cells plus a one-sided strict right inverse of the EM comparison
into `IdentityConnectedData`, proving exact square equations and permitting codomain normalization.
`CodomainRecognition.lean` is the earlier normalization artifact, not the recognition theorem.

These are coordinator-written and independently compiled helper results, not independent Ultramath
solutions. Each has an ordinary downstream consumer. Seven carrier and four cell-transport axiom
reports each contain exactly the three permitted axioms. The cell presentation and strict inverse are
premises, not derived from a bare Mathlib monadic equivalence. No unsupported fullness argument or
weakened object-identity premise is used.

```text
c623e2d991d3fc800626300eb6cdaeac5c21179f6a43dff17ba21b8908493b1c  AlgebraCarrierIso.lean
112d8824378ca5d6aac500d39a914e42f072e9fcce5b00a8a782434466de0bed  AlgebraCarrierIsoConsumer.lean
89a85897a5b4a4af7cb31b79c2197c944e3528d8f88be5d80870e3aa109fdd39  MonadicIdentityConnectedData.lean
404bc7ea32c7c1037c3b23666994ca8542532d45645955ff99bba7972fdcc451  MonadicIdentityConnectedDataConsumer.lean
```

## Accepted coalgebra Δ and complete AWFS (smxui0kpc/m1)

`AlgebraicCoalgebraProp4Distributivity.lean` constructs the central δ square and derives
`Δ_point`, `Δ_copoint`, `Δ_μ` and `Δ_δ` from actual vertical pasting and cofree uniqueness.
It packages `toAlgebraicWFS`, with `toAlgebraicWFS_toComonad` and `toAlgebraicWFS_toMonad` recovering
the input comonad and reconstructed second-factor monad by `rfl`. This completes the scoped coalgebra
AWFS extension without importing an AWFS or lifting operation to supply the desired distributivity.
It does not supply the concrete recognition presentation or the induced-composition comparison.

The coordinator replay rebuilt all prerequisites, raw core, new module, adapter and Type 0 consumer.
Eighteen axiom reports contain exactly propext, Classical.choice and Quot.sound. Only one consumer
line was wrapped after the replay. Final hashes:

```text
34a0eb3ee951d67f7f8bfcdb0416b919168d25ccbf31e93b5ab8baf650f80d90  AlgebraicCoalgebraProp4Distributivity.lean
953951a4add0b05bacb0691925e581b325351da1588e84400eb553a8723f3621  DistributivityConsumer.lean
e76598366972219d8f5ce7077169321c1dc4ba6ec3a208702a1c42fe87090e3d  DistributivityAudit.lean
```

## Accepted induced algebra composition (smxui0kpc/m2)

`AlgebraicAlgebraReconstruction.lean` proves the generic BG (2.11) free-composite square with actual
coherent lifting. From that lemma, `AlgebraicProp4RoundTrip.lean` proves the final Prop4 comparison:
`inducedCompAlgebra_eq_input`, `inducedVerticalComposition_eq_input`, actual two-stage lifting equality
`ofAlgebra_input_comp`, and `inducedCompositionOps_eq_input` with its nullary/binary component lemmas.
The common comparison square has unit adjunct the identity square, so free-algebra uniqueness gives
both full algebra structures without erasing unit or associativity.

This is a real composition round trip for arbitrary accepted input `D : Composition M`, not equality
only of underlying arrows or monads. The consumer exercises generic free-composite maps, both pastings,
indexed-algebra equality, two-stage selected lifting, identity composition, operation-package equality,
and explicit Bool-to-PUnit and PUnit-identity algebras. Original strict-monadic transport and the
resulting double-category comparison remain open; coalgebra composition recovery is separately open.

The coordinator replay compiled precisely the nine required modules: right-cloven implementation,
algebra data, composition, laws and cells, generic free-composite square, backward Prop4, round trip,
and its raw nonvacuity input. Every axiom report is exactly propext, Classical.choice and Quot.sound.
It uses no forbidden placeholders, and each new line is at most 100 characters. A mistaken first replay
whose input directory included discarded Probe files is not counted; the target-only replay passed.

```text
f59995e52a3e24756c105bb56c9537ebe374855ea8cc934e8f154ee813050662  AlgebraicProp4RoundTrip.lean
dfcd6f7249c13ecdeb8f65fd578d89fb7b0bfa7942e9a70279740e1fffe5371d  AlgebraicAlgebraReconstruction.lean
ae751c5d8d24d39c028729989f9ec791f913aec46b5fc8a71fe4d1bb90afb9c3  Prop4RoundTripConsumer.lean
efe7aa0b36bd44cf70089f613a37f42b829499577d4183b613564343802f39ca  Prop4RoundTripAudit.lean
```

## Accepted coalgebra composition round trip (smxukvdvg/m2)

`AlgebraicCoalgebraProp4RoundTrip.lean` proves the full coalgebra-composition comparison. The two
cofree transpose cells are built from coassociativity and counit naturality, their actual vertical
pasting is followed by reconstructed multiplication, and the resulting comparison has identity counit
square. Cofree uniqueness therefore identifies it with the input composite's structure map. The
reconstructed second GKR square is shown to be the universal second square via right unit, matching
its middle component to the common comparison. Full source-index/cell/control data are retained.

Public equations include full exact-arrow `inducedComp_eq_input`, identity and bundled vertical-arrow
forms, forward transport forms, canonical and pointwise lifting-operation equations, and
`inducedVerticalComposition_eq_input` for the entire `VerticalComposition K`, including identities,
composition, unit/associativity laws, vertical pasting, source cells and identity-map cells. This is
not reconstruction only of the first comonad or the second monad, and there is no second AWFS.

The ordinary consumer uses arbitrary `VerticalComposition K` and specializes to the accepted identity-
left Type 0 input, evaluating the complete input-package equality at identities on PUnit. Replay checked
all ten axiom reports are exactly propext, Classical.choice and Quot.sound. Dependencies named by the
participant are byte-identical to accepted §5.1.3 sources. The main is 513 lines and its consumer 56,
with every line <=100 characters. No placeholders or nonstandard axioms were found.

Final hashes:

```text
7f4dd20038df9f9a9a012e00c2cb7305b8405d2cdb2f9f5b8683b7f65ccedf2d  AlgebraicCoalgebraProp4RoundTrip.lean
0955b0a4c597ca3dc9cf05a3c42d6239a907bfad5f81c9782b9d0ebc5e95d4e8  Prop4CoalgebraRoundTripConsumer.lean
39a1111ae4d8b3ed01319fab23747f8683f964c1953e61d2672a14e7dcba88b1  Prop4CoalgebraRoundTripAudit.lean
```

This is the coalgebra composition round trip. The strict input transport and recognition comparison
remains the other active obligation; `smxukvdvg/m1` has so far produced only its normalized
factorization bridge, not the full concrete-cell/composition transport or full recognition.
## Exact remaining work and delivery constraints

Both algebra and coalgebra composition are now recovered. Recognition still needs the original
object-identity strict-monadic input transport and strict double-category comparison. Prop5 normalization or
a Mathlib monadic equivalence does not discharge those interfaces. `smxuhyh7s` was stopped without
using results. `smxui0kpc` has ended with its two scoped results. The new continuation `smxukvdvg`
has two Kimi members at 400 steps/720 minutes on strict recognition transport and
coalgebra-induced composition; no result from it is accepted yet.

Every new reconstruction/transport source is under 1,250 lines and each line ≤100 characters; the
algebra main now leaves 38 lines of headroom, so future comparison proofs need separate modules. The
older §5.1.3 prerequisites are retained byte-identically rather than presented as fresh lint repairs;
`AlgebraicCoalgebraDoubleAssembly.lean` retains its original 115-character namespace line. Any future
packaging must verify the exact selected dependency closure afresh, without changing the immutable
listed branch or confusing retained old style with new reconstruction acceptance. Any eventual
independent PR must
stay within 3,000 additions, include actual required dependencies, contain only `TauCeti/` changes and
not depend on another unmerged candidate. Archive paths, copied artifacts, `.scratch` overlays and
formatting corrections are not PR packaging or receipts. The repeated `cp -rs` overlay failure is kept
as `member-repeated-overlay-failure.log`, separate from independent passing replay logs.
