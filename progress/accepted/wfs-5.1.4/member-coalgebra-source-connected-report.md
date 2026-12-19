# Coalgebra strict recognition: checked scoped support and precise remaining gap

## Status

This is **not** the full original coalgebra recognition theorem. In particular, this directory does
not construct an AWFS from the original presentation and does not construct a strict double
isomorphism from the original `D`. The accepted generic coalgebra AWFS reconstruction is not
relabeled as such a comparison.

The checked result is the missing original source-connected/comonadic input and the concrete raw
first-factor comonad needed to continue that recognition theorem. It uses no opposite-category
dualization and no new recognition, AWFS, presentability, accessibility, cardinal, or lifting
premise.

## Original presentation and exact source cells

`ComonadicPresentation.lean` defines the direct original coalgebra presentation over the same
`D`, `H`, `V`, and concrete strict double functor `U`. It retains:

* `obj_eq` and the concrete horizontal-map equation;
* the genuine total vertical-arrow/square adjunction, with a right adjoint;
* `StrictCoEMInverse`, plus the separate other strict inverse law;
* the original identity-on-source structured cell.

No `StrictDoubleFunctor.vFunctor` is used for total arrows. The derived `rawSourceCells` proves the
identity-square equation and the exact ordinary `(1,f)` source-square equation, including the
original object-identity transports.

`ComonadicSourceConnectedData.lean` gives the generic transport:

```lean
Comonad.sourceConnectedData adj cells inverse : ArrowSourceConnected adj.toComonad
```

The full identity-map and source-map coalgebra equations are retained, not only pointed/copointed
structure. Public computation includes:

```lean
normalizedSourceViaInverse_f :
  (normalizedSourceViaInverse adj cells inverse a).f = sourceSquare a.A
```

`CoalgebraCarrierIso.lean` supplies the dual carrier-isomorphism transport with actual counit and
coassociativity proofs and the transported-map computation equation.

## Source normalization and concrete raw coalgebra input

`CoalgebraSourceNormalization.lean` exposes the source-normalized comonad and its middle/factorial
computations. Its public normalized functor map now has the raw first-factor form directly: its
left component is `φ.left`, while the old conjugated action is retained as `transportMap` with
`transportMap_left`. This removes latent raw/normalized dependent-map mismatches rather than
hiding them in additional transports.

For every original `P`, the following checked objects are available:

```lean
P.sourceConnectedData H V U : ArrowSourceConnected P.adj.toComonad
P.normalizedComonad H V U : Comonad (CArrow H)
P.normalizedComonadIso H V U : P.adj.toComonad ≅ P.normalizedComonad H V U
P.topSourceFactorizationData H V U
P.topSourceComonad H V U : FactorizationComonad (P.topSourceFactorizationData H V U)
```

The last object is a genuine raw `FactorizationComonad`. Its naturality, both counit laws, and
coassociativity are proved from the full normalized comonad laws. `topSourceComonad_δ` gives the
exact delta equation against the normalized comonad. The normalized factorization map and copoint
also have public equality lemmas in `ComonadicFactorization.lean`.

`originalComonadIsoNormalized` is just the direct original-to-normalized comonad isomorphism. This
directory does **not** claim a separately checked comonad isomorphism from the original comonad to
`topSourceComonad.toComonad`.

## Ordinary consumers and nonvacuity

`ComonadicRecognitionConsumer.lean` ordinarily imports the final factorization module and exercises:

* full carrier counit and coassociativity;
* exact normalized identity/source square equations;
* all four original `ArrowSourceConnected` hypotheses through the final construction;
* the original-to-normalized comonad iso and normalized counit source equation;
* the raw top-source delta, both counit laws, and coassociativity.

It also constructs `identitySourceComonad`, a concrete nonvacuous instance for the identity
comonad, rather than only quantifying over an abstract original presentation.

All 23 reports in `ComonadicRecognitionAudit.lean` contain exactly `propext`, `Classical.choice`, and
`Quot.sound`.

## Exact remaining mathematical interface

Set `K := P.topSourceComonad H V U`. Full coalgebra recognition still requires all of the following:

1. Construct an actual `FactorizationComonad.VerticalComposition K` from the original vertical
   identities and composition, including full counit/coassociativity, identity/composite coalgebra
   comparison equations, unit/associativity laws, vertical pasting, source cells, and identity-map
   cells. Their comparison with the original structured arrows must be proved, not assumed.
2. Apply the already accepted `V.toAlgebraicWFS`, delta/distributivity, and induced-composition
   round trip only after constructing that `V`. Recover the original comonad/second-factor monad in
   the form required by the concrete comparison.
3. Build the actual original strict double comparison to
   `CoalgebraArrow.doubleCategory V.toAlgebraicWFS`, with both strict inverse functors/laws,
   all original cells and pasting, `hom.comp forgetful = U`, and `hom.obj a = a`.

An optional extra recovery module for a raw-comonad isomorphism was attempted but stopped on
repeated dependent identity-cast failures. The failed source is deliberately excluded under
`.scratch/ComonadicRecovery-failed.lean`; no theorem from it is used. The original normalization iso
is not silently presented as that unproved raw recovery or as the missing double comparison.

## Verification

From this directory, run `./verify-final.sh`. The final clean replay passed:

* exact 19-source Tau Ceti import closure, 5,124 lines, dependency-first;
* pinned `lake env lean -DwarningAsError=true` with aligned `LEAN_PATH` overlays;
* `.olean` and `.olean.server` outputs for every module;
* the ordinary consumer and all 23 permitted axiom reports;
* every file under 1,250 lines and every line at most 100 columns;
* no sorry/admit/custom axiom/native_decide/set_option/nolint and no abandoned Probes;
* identical before/after source-manifest hashes.

There is no PR-sized package, PR, CI, canonical-source, or upstream receipt claim. No old member,
canonical Tau Ceti, or comparison source was changed.

Console log: `logs/final-replay-console.log`. Per-module logs and before/after manifests are under
`logs/final/`.

Principal source SHA-256 values:

```text
d6d1c8e7e8deaa535e773bc404b388f0997477878c29a0ebe6e421d5e2608d6b  CoalgebraCarrierIso.lean
1fa084131e3132f6e3c37434197a57137dd9e76a5b44448cb92dbe2466beff83  CoalgebraSourceNormalization.lean
0ee08df501e25382697764418cb440a72edb39412ab338831ec3baa01b68c59a  ComonadicSourceConnectedData.lean
771bc63dec2cddabf23a1aaaa2e1a31e05fc0645e481a3f861186a70b1643cb8  ComonadicPresentation.lean
397d7cb14d881a8637004be42e56741b0fad6d013fd65fbdf61b440af3649986  ComonadicFactorization.lean
f7a03a298315fdb4b8948880a266abcf0ea0819710b16c6a45cfbec7ffbcb379  ComonadicRecognitionConsumer.lean
6142ac489d6047019705411ae373460ac15dc1361c654d6f54739754f2e03abd  ComonadicRecognitionAudit.lean
53cd4da3c855fc7f5e6655d7165fa3dab86c27c6384e088e5a34bbb95d9dcc9f  verify-final.sh
```
