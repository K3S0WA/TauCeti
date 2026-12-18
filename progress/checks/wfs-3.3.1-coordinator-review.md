# WFS §3.3.1 coordinator review

## Exact statement and proof scope

The roadmap defines `Clov(L)` as coalgebras for the first-factor copointed endofunctor and
`Clov(R)` as algebras for the second-factor pointed endofunctor of a chosen functorial
factorization. The canonical `ClovL F` and `ClovR F` abbreviations are exactly
`CopointedEndofunctor.Coalgebra F.lFun F.copoint` and
`PointedEndofunctor.Algebra F.rFun F.point`, not new structures or implicit inaccessible objects.
They depend on the actual `F`, not just on the enclosing classes.

Only a category and `F` occur in these generic definitions. WFS, AWFS, accessibility, local
presentability, cardinal and endpoint-presentability hypotheses are absent. `ClovL.ofSection`
consumes an arrow `f`, `s : f.right ⟶ F.Z.obj f`, and exactly `f.hom ≫ s = F.i.app f` with
`s ≫ F.p.app f = 𝟙 f.right`. `ClovR.ofRetraction` consumes an arrow `g`,
`r : F.Z.obj g ⟶ g.left`, `F.i.app g ≫ r = 𝟙 g.left`, and `r ≫ g.hom = F.p.app g`.
The remaining structure-square identity components and the (co)unit equations are proved inside
the constructors using the existing pointed APIs; they are not shifted into public premises.
Corresponding eliminators, object and raw-structure computations, naturality, `homMk`, strict
forgetful functors and existing `structuredLift` behavior are all present.

`ClovL.homMk φ h` uses exactly the nontrivial right coalgebra compatibility; the left identity
component follows from the coalgebra law. `ClovR.homMk φ h` dually uses the left algebra
compatibility. Thus public cloven-map morphisms have complete introduction/eliminators rather
than only object constructors. No new lift proof or parallel coalgebra/algebra definition was
created.

## Candidate review and independent replay

Run `smxt1cf07` explicitly used two Kimi members. One full constructor/equifier candidate was
returned once for a roadmap-process line in the canonical docstring, corrected it, and was then
independently replayed before acceptance. The replay rebuilt all eleven accepted dependencies and
the final candidate from text, with every inherited source byte-identical to canonical. Ordinary
imports then passed generic inverse/right constructions, all four object equations and the
Bool/nonidentity checks; all 25 selected axiom reports use only
`propext`, `Classical.choice`, `Quot.sound`.

The second direction contributed public `homMk` constructors and an algebra/coalgebra core with
strict naturality/forget and concrete checks. They were checked in a separate combined replay,
not accepted by report alone. This direction's roadmap-section docstring was rejected, and it then
exhausted its own model budget. The swarm ended solved through one accepted full candidate. It is
not recorded as two accepted solutions, and no rejected documentation was copied to canonical.

The integrated source is `2fe94331ff`, after which canonical modules include the accepted cloven
objects/constructors, `homMk`, the cloven lift, public generic identity-left left/right
constructions, and Bool calculations. The concrete test file uses ordinary public imports rather
than `import all`.

## Meaningful concrete checks

For identity-left factorization, names `identityLeftClovL` and `identityLeftClovR` respectively
package an isomorphism with its inverse section and an arbitrary arrow with identity right
retraction. The Bool identity is an explicit left-cloven object. On the other hand any assumed
two-equation left structure for the nonidentity `q : Bool ⟶ PUnit` forces the same `s unit` to be
both `false` and `true`; `boolUnit_not_clovenL` proves this cannot happen. This demonstrates why
the generic isomorphism example cannot be extended to every arrow.

The same nonidentity `q` carries `boolUnitClovR`, with `r = 𝟙 Bool`. Here `i_q = 𝟙 Bool`, so the
right equations are genuine identities: the identity retraction satisfies `r ≫ q = p_q = q`. No
section of `q` is invented. Its object, raw structure/retraction, forgetful values, and generic
cloven equations are public. The explicit square from the Bool identity to `q`, public `homMk`
self-morphisms and cloven lift are also computed; the lift map and two required factors are
identities/corresponding original morphism components.

The broader coproduct-injection/split-surjection classification in the roadmap Checks is not
substituted for these identity-left tests. It remains a later explicit witness target, not a claim
made here.

## Dependency cleanup without weakening content

Initially the module also exposed forwarding wrappers around existing endofunctor-inserter and
(co)unit-equifier equivalences. Those wrappers forced an accepted/new closure of 13 modules and
3,948 lines, over the PR-size gate. A known oversized-verifier failure was not repeated.
Candidate `8b3e7c6962` was isolated to inspect that closure but not run or represented as a
passing receipt.

The existing AL modules already provide those exact equivalences and their strict forgetful/unit/
counit APIs; duplicating forwarding aliases is unnecessary for the actual cloven definition.
Commit `fbdf21debe` removes only those wrapper declarations and their two forwarding imports.
It does not remove any existing AL result or any cloven object, equation, morphism, forgetful
functor, lift or required concrete calculation.

The reduced core was rebuilt in a separate ten-module overlay: eight accepted files, the generic
Cloven module, and the public ClovenChecks module. All compiled under the pinned toolchain. Its
genuine direct closure is 2,404 lines, not a one-file reduction, and it obeys the size gate by
keeping the generic module independent of optional forwarding imports rather than by changing the
mathematical statement. It uses `Realization`, pointed/co-pointed categories, and ordinary factor
APIs, as required by the primary source.

Authoritative source hashes are:

```text
77cf26ca7138cb53df61a20bae9625437cc654146c6af5f649a73ba79b356789  TauCeti/CategoryTheory/MorphismProperty/Cloven.lean
55474838ef58a48373dc9283eba4858a1fe349ff7ae344fa8f0edcb592a07e3e  TauCeti/CategoryTheory/MorphismProperty/ClovenChecks.lean
```

The focused ten-module source build output is retained [here](wfs-3.3.1-core-build.log), and the
independent ordinary-import/axiom replay from the accepted candidate is
[here](wfs-3.3.1-replay-checks.log). The latter includes the optional forwarding checks too, but
is not counted as a complete repository result after their removal; the current core itself and
all remaining checks were compiled again separately.

## Q3–Q5 and verification boundary

Q3: there are no generic mathematical premises to delete beyond a category and explicit `F`.
`F` is structurally required to specify these copointed/pointed categories. Both constructor
equations are the actual definition, not an extra axiom. `IsIso f` in the generic positive example
is justified non-vacuously by the exact nonidentity Bool obstruction; no converse necessity claim
is made. Section/retraction compatibility in `homMk` is precisely the existing category hom law,
not an additional global coherence assumption.

Q4: only the ordinary category universes occur. No cardinal or accessibility premise leaks into
the type of `ClovL`/`ClovR`. The existing category instances are inherited through the abbrevs,
and categorical `inv` is marked `noncomputable` only where the generic isomorphism constructor
requires it. No global instances were added.

Q5: canonical module documentation uses mathematical statements and GKR equations, not roadmap
process citations. Declarations use `module`, `public import`, and `public section`. The files
have no `sorry`, new axioms, `native_decide`, `set_option`, HEq or transport repairs; long lines,
unused aliases and ordinary imports were checked. The two early section-reference docstrings and
their rejection/repair are listed in `progress/MISTAKES.md`.

Current upstream was refreshed to `7c1dc625ec854d7320fc94edbe033635cfcdffe3` and merged as
`f229309a65`; the new logic-only commit does not affect these imports. The latest roadmap's
§3.3.1/§3.3.3 source text is unchanged. Exact open searches for WFS/cloven/Clov remain zero.

Complete verifier `jmxt2cihy` has now passed at isolated `3e89094435019c910f07e0fcf9aa1e473d513fc7`
against `ee9a02b7a0`. The [receipt](wfs-3.3.1-receipt.json) has `ok:true`, `complete:true`,
`dirty:false`, exactly ten files, and all six steps passing. Its [actual output](wfs-3.3.1-verify.log)
reports **ALL LOCAL CHECKS PASS**: build 44s, test 39s, lint 184s, 452 declarations with zero
axiom violations, and all 73,931 modules opted into the module system. All ten canonical,
receipt-head and isolated working sources were rechecked byte-for-byte after the result. This is
the passing scoped local result; it is not upstream CI or external review.

Next, §3.3.3 is active as `smxt2g3g0` because its only dependency is this cloven API. Its exact
left/right lift and required compatibilities are checked against original GKR Lemma 2.12;
§3.3.2 is separately waiting on its fuller AccessibleLimits prerequisites rather than being hidden
in the current candidate.
