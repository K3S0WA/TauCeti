# WFS 5.1.4 scoped reconstruction review

2026-12-19T23:38:05Z

## Scope, not recognition

**Original algebra and original coalgebra strict-double recognition are both accepted in this
archive.** This is a checked proof bundle, not a canonical recognition file, PR-scoped receipt, PR,
CI result, or upstream approval. The existing §5.1.3 branches and receipts are untouched.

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

This is the coalgebra composition round trip. The strict concrete-cell, normalized factorization and
composite carrier development below is a separate result; full normalized composition transport and
recognition comparison remain open.

## Accepted strict carrier isomorphism and composite algebra (smxupf4l4)

Both independent directions are accepted after coordinator replay. The primary raw-composite
formulation (`m2`) proves equality of arbitrary raw composites once, applies it to the strict-inverse
carrier equalities, and identifies the total image of the original vertical pasting by
`total_precomposite_raw`. Its `precompositeIso` is obtained from the resulting whole-arrow equality.
Neither its statement nor `precomposite`, `compositeArrow`, their endpoints or any `Presentation`
premise changed. `compositeAlgebra` uses the accepted `Algebra.ofCarrierIso` and has the exact
ordinary composite carrier by `rfl`. It uses no `StrictDoubleFunctor.vFunctor` and no elimination of
inverse-object-dependent equalities.

The alternative structured-arrow proof (`m1`) instead keeps the two strict-inverse `CIso`s, uses
`Arrow.w` on their components, proves the midpoint pasting equation from `precompose`, and explicitly
reassociates the three-component equations. It proves the same unchanged `precompositeIso` and
`compositeAlgebra`, so both are retained as independently checked solutions rather than conflated
with the earlier abandoned formulation.

Fresh hash-pinned coordinator copies built the accepted carrier helper, Cells, Factorization,
Composition and each ordinary-import consumer warning-fatal in dependency order. The primary and
alternative consumers contain respectively 14 and 13 axiom reports, all exactly propext,
Classical.choice and Quot.sound; the primary checks `total_precomposite_raw` and the exact carrier
by `rfl`, while the alternative checks the same exact iso/algebra interface. Before/after source
manifests match. The old HELP outline remains historical evidence and is not part of these sources.

```text
7712ed61281ed2603bdb94777f1090cf7679f67b59bb429813f270b17ddf3c04  src/TauCeti/CategoryTheory/MorphismProperty/AlgebraicStrictRecognitionCells.lean
bea4056fdfafd764772bec462d6e6bbb372e6943d8552ea46238c99a82acc324  src/TauCeti/CategoryTheory/MorphismProperty/AlgebraicStrictRecognitionFactorization.lean
a0523c77f4f28f9ef90858900efe022f818c4836fbcb1e457ab32d3f39e3fc2f  src/TauCeti/CategoryTheory/MorphismProperty/AlgebraicStrictRecognitionComposition.lean
a4fbd3d70b1e0d99a3cedf684af64380ca11e1ef028795a77d1c73c702656a21  StrictRecognitionConsumer.lean
8808306a59b4fc2005b6bac006e03eed8d9e205254240334704e4f9c450b53b7  alternatives/structured-arrow/AlgebraicStrictRecognitionComposition.lean
f0a91ad5d141e23e5e4c4a904e8e7f0a381fb043a76df254e9eca118b2c7a29a  alternatives/structured-arrow/StrictRecognitionConsumer.lean
```

The archive gained six strict-carrier Lean sources; the subsequent comparison section gives the current total. This scoped recovery
is not normalized Prop4 composition/AWFS transport or comparison with the original strict double
category. `smxuqadle` continues at the same limits; its conditional comparison acceptance is
documented below, while the concrete normalized composition remains active.

## Accepted conditional strict-double comparison (smxuqadle/m2)

`strictDoubleIsoOfVerticalLaws` now constructs a genuine
`StrictDoubleIso D (AlgebraicWFS.doubleCategory Q.toAlgebraicWFS)` from a real
`Q : Prop4.Composition P.identityConnectedData.topRightMonad` and the two exact forward identity/
composition comparisons `hid` and `hcomp`. It provides both strict double functors and both inverse
laws, uses the actual strict EM inverse and both genuine monad isomorphisms, and recovers the
original concrete `U` after the AWFS forgetful functor. `P.obj_eq` preserves the roadmap's
identity-on-objects premise. `forwardVertical_id_of_comparison` and
`forwardVertical_comp_of_comparison` reduce its two inputs to equality with `Q.id` and `Q.vcomp` on
the original comparison vertical arrows. The ordinary consumer checks all of these interfaces.

Full monad algebra transport, strict vertical round trips, original-cell faithfulness, cell
reindexing and both inverse laws are proved. This is **conditional comparison infrastructure**, not
full recognition: the concrete normalized `Q` and its raw equations are accepted below, so this
bridge is specialized to the final algebra strict double iso.
No new comparison premise, AWFS input, cardinal/accessibility assumption or dropped EM law was added.

The coordinator replay used fresh staged copies and built all 24 declared modules in dependency
order with pinned Lean 4.37 and warnings fatal. Every target and the ordinary-import consumer passed;
all 14 axiom reports contain exactly propext, Classical.choice and Quot.sound. Input manifests match
before and after. The helper hashes are:

```text
894ade0a7b6c02b67ce73ddf471f436cecdd281e78b1ec4c35d2ede9a41afad3  strict-double-comparison/src/MonadTransport.lean
4ca6a7e0349d62529a99582764d4dfdc4102426164e54db4ae872a6dbfb88251  strict-double-comparison/src/VerticalReindex.lean
db4c185155e19b944dee5cb0e7287a50e3f6a8e1a48740b64d55028cb8150a6c  strict-double-comparison/src/ForwardComparison.lean
4ef643049f76fdb234d8cf5c679c67efecaa68d59e0341d9991fc4118bcc18dc  strict-double-comparison/src/InverseComparison.lean
23784cf478958b9243b0fbba7e872553b5dbbc9aeda6b50e58c204993754f6c9  strict-double-comparison/src/StrictIsoComparison.lean
0ede8b143826b3508626fae9b646d5bdef319ca779a0ad557bddf02701d2a134  strict-double-comparison/StrictIsoConsumer.lean
```

Ten of the 24 inputs were already archived; the 14 newly added dependencies and helper/consumer
sources bring the [manifest](manifest.sha256) to 50 files, all hash-checked. The selected complete
comparison import closure is **6,416 lines**, so no PR-sized receipt or independent non-stacked
package is claimed. Direction 1 subsequently supplied `Q`, as recorded next.

## Accepted normalized composition and AWFS (smxuqadle/m1)

`P.topComposition H V U : Prop4.Composition P.identityConnectedData.topRightMonad` is now a complete
normalized composition from the original accepted `Presentation`. It uses the actual original
identity and accepted exact-carrier `compositeAlgebra`, transports along the two genuine monad
isomorphisms, and supplies full `id_comp`, `comp_id`, `assoc`, `vId` and `vCompOn` fields through
original structured cells, strict-inverse comparisons and complete EM laws. No AWFS, extra
comparison, presentability, accessibility or cardinal premise is supplied.

`P.topAWFS` applies accepted `Composition.toAlgebraicWFS` only after that composition is built. It
recovers `topFactorizationData` by `rfl`, recovers the raw right monad exactly, and gives genuine
monad isomorphisms to the normalized monad and original adjunction monad. The ordinary consumer
exercises identity and binary operations, both unit laws, associativity, factorization recovery and
raw monad recovery. Original strict-double recognition and raw `Q.id`/`Q.vcomp` comparisons are not
claimed from this result alone.

The coordinator independently replayed the exact 19-source closure in dependency order with pinned
Lean 4.37 and warnings fatal, including all unit and associativity modules, `.olean.server` files and
an ordinary-import consumer. All 15 axiom reports are exactly propext, Classical.choice and
Quot.sound; source hashes match before and after. The exact closure is 4,887 lines, and the member's
new scoped work including consumer is 2,267 lines. Neither subtotal is a PR-sized complete package.

```text
600b18897e213257152a1f0485ce05f8b6a2d61e38fdaf3043c0d3eb6a5925cd  src/TauCeti/CategoryTheory/MorphismProperty/AlgebraicStrictRecognitionNormalizedComposition.lean
6b987a486c113bd15c7f3b3baf344290d32761cf20ecfa3e5a29b52e919eee0b  StrictNormalizedCompositionConsumer.lean
```

Nine of those 19 sources were already archived; the ten newly archived ones make 60 unique,
hash-checked Lean files. Independent replay of the separate generic `Prop4.Composition.transport`
helper also passed with eight permitted axiom reports. `smxuuzpfi` now continues with two Kimi/max
members on those remaining questions. The algebra direction is accepted next; the original
coalgebra comparison remains active.

## Accepted original algebra recognition (smxuuzpfi/m1)

For `Q := P.topComposition H V U`, `P.topStrictDoubleIso H V U` is a genuine
`StrictDoubleIso D (AlgebraicWFS.doubleCategory Q.toAlgebraicWFS)` with **no `hid`, `hcomp`, or
other additional recognition premise**. `comparisonVertical_top_id_raw` and
`comparisonVertical_top_comp_raw` prove the exact original comparison against `Q.id` and `Q.vcomp`.
They feed accepted `forwardVertical_id_of_comparison`, `forwardVertical_comp_of_comparison`, and
`strictDoubleIsoOfVerticalLaws`. The final `hom.comp forgetful` equals the original `U`, `hom.obj a`
equals `a` by `P.obj_eq`, and `inv.obj a` equals `a` by `rfl`.

The identity equation uses canonicality of full identity-arrow algebras and `U.vMap_id`. For binary
composition, equality-cast algebra isomorphisms force strict algebra equality,
`originalCompositeIso` identifies the exact original composite with the comparison of its original
pasting, and strict inverse laws identify that pasting with `edgeComp V f g`. Composite monad
transport then gives the full normalized algebra equality; `U.vMap_comp` supplies the exact ordinary
composite carrier. The ordinary consumer exercises the raw equations, complete normalized algebra
identities, both strict double inverse laws, final forgetful recovery and both object equations.

`StrictIsoComparisonJoined.lean` makes the accepted normalized and comparison branches import-
compatible by reusing three statement-and-proof-identical helpers from normalized `VerticalCells`:
`horizontalTransport_heq`, `hMap_self_heq`, and `inverse_comparison_map_heq`. Its only other changes
are that import and module documentation; every other declaration is retained from accepted
`StrictIsoComparison.lean`. No accepted source was modified and no mathematical content was hidden.

The independent staged replay built the exact 34-source/8,901-line dependency closure in order with
pinned Lean 4.37, warning-fatal checks, required server facets, no Probes, documented `change` steps,
and identical before/after hashes. All eight axiom reports, including `topStrictDoubleIso`, are
exactly propext, Classical.choice and Quot.sound. The complete closure exceeds the PR cap, so there
is no PR-sized/canonical receipt or CI claim.

```text
a21eb5d0820f79808333bafe23197552d09d689dc02c8703be818d46d0e6979d  final-recognition/src/FinalStrictRecognition.lean
59060dcde15b7683a33f5885e21d19e5c0e52999fa14b94cd4365b36185a9c09  final-recognition/src/StrictIsoComparisonJoined.lean
245eec618676f5f328f50ab63ffdd7c5b34f03b219f6a15f9ab5e7448051265e  final-recognition/FinalStrictRecognitionConsumer.lean
```

These three sources bring the archive to 63 hash-checked Lean files. Original well-scoped raw
coalgebra AWFS data and composition recovery remain useful, but the corresponding original
strict-comonadic/double-category comparison is still active in `smxuuzpfi/m2`. The full WFS 5.1.4
programme is not complete until that independent comparison is established.

## Accepted coalgebra source-connected/raw-comonad support (smxuuzpfi/m2)

The direct `ComonadicPresentation` retains the original object/horizontal identities, right
adjunction, strict co-EM inverse and comparison-inverse law, and actual source cells. It derives
`sourceConnectedData : ArrowSourceConnected P.adj.toComonad`, including full carrier counit/
coassociativity and exact identity/source equations. Source normalization supplies a genuine
original-to-normalized comonad isomorphism, not an asserted original-to-raw-first-factor iso.

The concrete `P.topSourceComonad H V U : FactorizationComonad (P.topSourceFactorizationData H V U)`
has exact δ computation, naturality, both counit laws and coassociativity. `CoalgebraCarrierIso`
provides actual coalgebra carrier transport. The ordinary consumer checks the full source-connected
and raw-comonad interfaces and constructs a nonvacuous `identitySourceComonad`. No opposite
categories, AWFS comparison, or generic EM-equivalent recognition substitute is used.

Coordinator independently replayed all 19 exact dependency-closure sources with pinned Lean 4.37,
warning-fatal checks and audited ordinary consumers. All 23 reports have exactly propext,
Classical.choice and Quot.sound, with matching before/after hashes. The member's factorization
module docstring could be read as asserting a separately checked raw-first-factor iso to normalized
and original comonads. The accepted report explicitly disclaimed that assertion; the coordinator
then corrected only that header and replayed the complete closure. Final source is `15b464fbd5…`,
replacing member hash `397d7cb14d…` only in documentation. This adds one line, so the checked
closure is 5,125 lines after updating the count guard. The declaration and all 23 reports are
unchanged.

```text
d6d1c8e7e8deaa535e773bc404b388f0997477878c29a0ebe6e421d5e2608d6b  coalgebra-source-connected/CoalgebraCarrierIso.lean
1fa084131e3132f6e3c37434197a57137dd9e76a5b44448cb92dbe2466beff83  coalgebra-source-connected/CoalgebraSourceNormalization.lean
0ee08df501e25382697764418cb440a72edb39412ab338831ec3baa01b68c59a  coalgebra-source-connected/ComonadicSourceConnectedData.lean
771bc63dec2cddabf23a1aaaa2e1a31e05fc0645e481a3f861186a70b1643cb8  coalgebra-source-connected/ComonadicPresentation.lean
15b464fbd5284a25677d7c9521044e56bf56826f88ece9abf7df277a7c623b33  coalgebra-source-connected/ComonadicFactorization.lean
f7a03a298315fdb4b8948880a266abcf0ea0819710b16c6a45cfbec7ffbcb379  coalgebra-source-connected/ComonadicRecognitionConsumer.lean
6142ac489d6047019705411ae373460ac15dc1361c654d6f54739754f2e03abd  coalgebra-source-connected/ComonadicRecognitionAudit.lean
```

These seven new files give a 70-source checked archive. This is a scoped input/raw-comonad result,
not coalgebra recognition. Full `FactorizationComonad.VerticalComposition K`, the original identity/
composition comparisons, AWFS recovery, and a strict double iso back to the original `D` remain
open. The optional failed raw-recovery source is retained only as excluded `.txt` failure evidence;
no theorem from it is used. `smxuxxars` continues with two Kimi/max members on vertical composition/
AWFS and the original strict coalgebra double comparison. No PR-sized package or CI is claimed.

## Accepted original coalgebra recognition (smxuxxars/m2)

The final `P.topStrictDoubleIso H V U` is a genuine
`StrictDoubleIso D (CoalgebraArrow.doubleCategory (P.topSourceAWFS H V U))` for the original
`ComonadicPresentation`. It has no auxiliary vertical-composition, AWFS, `hid`, `hcomp`, comparison,
lifting, accessibility, cardinal, or presentability premise. Its two raw equations go directly
through the original `Q.idArrow` and `Q.compArrow`. Both strict inverse functor laws, actual `PLift`
cells, both pastings, original object/horizontal equations and boundary transports are retained.

The genuine full `topSourceVerticalComposition` is built first from original vertical identities
and composites. The reconstructed `topSourceAWFS` afterwards recovers the normalized factorization,
raw first-factor comonad, vertical-composition second-factor monad, and complete induced vertical
composition. `originalComonadIsoTopSourceComonad` and `originalComonadIsoTopSourceAWFS` establish
genuine recovery from the original adjunction comonad, including its map, counit and
comultiplication, rather than specializing a generic AWFS. The final ordinary consumer explicitly
checks the strict inverse laws, the original raw identity/composition equations, `hom.comp
forgetful = U`, `hom.obj a = a`, `inv.obj a = a`, and all those AWFS/comonad/monad recovery laws.

Coalgebra transport, strict co-EM inverse object laws, boundary-cast strictness and actual source
cells drive the raw binary proof. The comparison bridge transports all original source cells and
uses full vertical reindexing and strict co-EM faithfulness to obtain the two strict double functors,
both inverse equalities and all cell laws. Direction 1's vertical composition, recovery, AWFS and
raw comparison modules are used inside that final checked result; they are not separate claims.

The ordinary `AlgebraicCoalgebraProp4` implementation is compiled once and exposed by a canonical
ordinary-import adapter, so the support and round-trip branches do not duplicate its declarations.
This resolves the joined module owner explicitly without hiding a hypothesis or deleting content.
No opposite-category substitution or `StrictDoubleFunctor.vFunctor` replacement is made.

Independent coordinator replay used fresh hash-pinned copies of the actual accepted joint graph:
all 50 sources (11,993 lines) built dependency-first with pinned Lean 4.37, warning-fatal checks,
required `.olean.server` artifacts and the ordinary final consumer. Before/after manifests match.
All 17 reports contain exactly propext, Classical.choice and Quot.sound. The complete closure is
over the PR cap, so this is not a PR-sized package, canonical receipt, CI result or merge claim.

```text
ce35d8fe15e77f07e33fbc79f0a83af665a9eeab15212c63093775972c86c3a5  coalgebra-double-comparison/src/CoalgebraConcreteRecognition.lean
c0397c20ee4699114864495bc89bf8961a088da845cc30df518b23dc184cf903  coalgebra-recognition/src/ComonadicComparison.lean
ead8926b0f9d29a9466691cc456bfe2b5fe23537bce7c0f6fbdaa7771c991a1a  coalgebra-recognition/src/ComonadicVerticalComposition.lean
5056c3453cb19d445a61c9c7d027475ea9c24e6744faf2292d2f5950c3a23cb1  coalgebra-recognition/src/ComonadicAWFS.lean
7df4eddf4cb0185c8a0868e184f0a7075824a93e0b3e7b3b2f31659e2a364a6f  coalgebra-double-comparison/src/FinalCoalgebraRecognitionConsumer.lean
```

The final 22 new source/consumer/adapter files bring the archive to 92 checked Lean sources. This
completes both original algebra and coalgebra recognition proofs. The remaining work is packaging
into independent TauCeti-only contributions within the 3,000-line cap, plus auditing the next
eligible roadmap target; it is not an unproved mathematical gap in either strict recognition.

## Exact remaining work and delivery constraints

Both induced algebra and coalgebra compositions, normalized composition/AWFS transport, original
algebra strict-double recognition, full source-connected coalgebra vertical composition, and
original coalgebra strict-double recognition are now established. WFS 5.1.4 therefore has a complete
proof bundle. The remaining work is independent packaging, then selection of the next target whose
roadmap prerequisites are actually available; no remaining strict-recognition obligation is hidden.
The earlier Prop5 normalization, carrier isomorphism and monadic equivalence results were used only
as scoped support, not as substitutes for either complete recognition theorem. `smxukvdvg` and
`smxupf4l4` have ended with those scoped results; only the later runs discharge full recognition.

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

## Accepted delivery and target-eligibility audit (smxv0glqc)

Upstream main `4e8db4f9d0f5fe23856161a2fa1151e15d6a6ff1` was freshly audited. A complete
single-PR WFS 5.1.4 delivery is rejected: algebra needs 39 modules/10,206 fresh additions after
including five cached prerequisites, while coalgebra needs 45 modules/10,398 after excluding five
upstream-identical rebuilt modules. This proves no legal current canonical recognition package,
not a defect in the accepted mathematical proof bundle. Canonical root/declaration ownership and
pending generic prerequisites must be resolved rather than omitted or stacked.

The generic EM carrier module and canonical checker total 117 additions. Coordinator independently
compiled both with warnings fatal and ordinary imports, checked their expected source hashes and
`.olean.server` artifacts, and validated seven exact permitted axiom reports. This is an independently
verified preparation option, not canonical integration or a PR/branch authorization. The proposed
2,483-line raw alternative is only conditional consolidation: five base declarations already occur
in older candidates, and its historical Type-0/consumer dependency is not a valid canonical free
consumer. No silent replacement, alternate owner, or downstream recognition submission was approved.
Full targets wait for generic prerequisites upstream and fresh base-to-candidate measurements.

The eligibility audit independently selected AccessibleLimits §7.1.3: exact accessible-category
complete-if-and-only-if-cocomplete statement and its present §7.1.1/dense/reflection prerequisites.
WFS 5.2.2 remains blocked on full AccessibleLimits §5.1.3 and §6.1.1, although §7.1.2 is now
present upstream. This target selection does not put complete WFS 5.1.4 on upstream main or open a
PR/intention/comment. Primary audit: `progress/checks/next-target-eligibility/` and
`progress/checks/wfs-5.1.4-delivery/`; carrier replay: `progress/checks/carrier-delivery-review/`.
