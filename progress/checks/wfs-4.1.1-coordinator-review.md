# WFS §4.1.1 coordinator review

## Exact statements, no extra premises

The original source requires two class identities and the fact that the corresponding lifted
pairs form a weak factorization system whenever that exact pair has factorizations. Both were
implemented with no accessibility, AWFS, cardinal, small-object or endpoint-presentability
premise.

For an arbitrary category `K` with left adjoint `V : K ⥤ M`, an existing WFS `(L,R)` on `M` gives

```lean
(L.inverseImage V).rlp.llp = L.inverseImage V.
```

Its pair is exactly `L.inverseImage V` and `(L.inverseImage V).rlp`. The companion theorem
assumes precisely `HasFactorization (L.inverseImage V) (L.inverseImage V).rlp` and gives a WFS
for that same pair. `leftLifted = L.inverseImage V` and `leftLifted_iff` provide the public
membership API; there is no alternative stricter right class.

For `adj : V ⊣ G`, `Adjunction.llp_map adj T` proves
`(T.map G).llp = T.llp.inverseImage V` by direct transposition and the strict-image arrow
isomorphism API. With Mathlib's chosen `V.rightAdjoint`, `L = R.llp` puts this in the form
`L.inverseImage V = (R.map V.rightAdjoint).llp`, and Mathlib's `llp_rlp_llp` completes the
identity. This uses a legitimate adjunction witness selected by the existing instance, not an
additional public right-functor parameter.

For a right adjoint `U`, the right-lifted pair has left class `(R.inverseImage U).llp` and right
class `R.inverseImage U`:
`(R.inverseImage U).llp.rlp = R.inverseImage U`. The exact same pair is used in the
HasFactorization and WFS conclusions. `rightLiftedPair` publicly exposes both projections, rather
than replacing the left class by the right lifting class itself or interchanging the duals.
`rightLifted_llp_rlp_of_adjunction` uses `rlp_eq_of_wfs`, `adj.rlp_strictMap`, and
`rlp_llp_rlp`; the instance-facing theorem uses the existing `Adjunction.ofIsRightAdjoint U`.
Its WFS proof gives the exact rlp equality and rfl llp equality; it infers only the explicitly
supplied pair's factorization. No categorical opposition, transport fix, HEq, eqToHom or erw is
used.

Both directions were independently proved by separate members and reviewed from their source,
rather than accepted from reported class names. There was no generic `HasFactorization` obligation
inferred from no data: it appears only where the source promises WFS from factorizations.

## Concrete checks and formal source comparisons

The left public `LiftedChecks.lean` uses `Type 0` identity adjunction with the established
`(isomorphisms, ⊤)` WFS. `boolIdentity_leftLifted` proves positive class membership and
`boolUnit_not_leftLifted` evaluates a purported nonidentity isomorphism at both booleans to force
a contradiction. `typeIdentity_llp_map` exercises the explicit adjunction `Adjunction.id`.
The exposed factorization computes first factor `𝟙 Bool` and the original `Bool ⟶ PUnit` map;
its named HasFactorization proof consumes exactly that data before applying the generic WFS
constructor. No small-object existence proof is silently invoked.

The right public `RightLiftedChecks.lean` supplies its concrete inverse-image pair with the same
WFS, uses `inverseImage_id` and `⊤.llp = isomorphisms`, and derives the lifted WFS from the new
generic theorem. Its pair computes to `(⊤.llp, ⊤)`. Bool-to-PUnit is demonstrated to be in the
right class but not the left class: the left class is identified with isomorphisms and the map is
not bijective on the distinct booleans. A preliminary unannotated `⊤.llp` error was repaired by a
type annotation, not by a theorem replacement.

Direct ordinary sources contain computation and example declarations, not `#print` audit blocks.
An independent ordinary replay rebuilt the generic left source and all concrete factorization/type
examples plus a twelve-axiom-list/two-axiom-free audit, covering all 14 outcomes. The right generic
and concrete replay rebuilt all eight needed files, the exact class identity consequence and the
nine output axiom reports; only `propext`, `Classical.choice` and `Quot.sound` appear. See
`wfs-4.1.1-axioms.log` and `wfs-4.1.1-right-axioms.log` after the release copy. All copied inherited
sources were checked against canonical rather than assumed equivalent on the basis of filenames.

The generic left module has four independent category universes; the right has four corresponding
universes as well. There is no cardinal universe `w`, accessibility predicate or local-presentability
premise anywhere in the generic API. Accepted accessible-category input is used only in concrete
checks. Any identity adjoint instances are proof-local in the examples, never registered globally.

## Reuse and dependency closure

The generic statements directly consume existing `LiftingProperty` and Mathlib's
`WeakFactorizationSystem`; `llp_map` lives in the new left-lifted source. That did not modify the
inherited `LiftingProperty.lean`. An apparent helper comparison was resolved by reading the actual
new `Lifted.lean`, not as a canonical tree mismatch. The real accepted `Accessible` dependency
closure required for concrete factorization data consists of its four small-object/colimit modules
and the accessible WFS module itself.

The integrated scoped verifier includes exact changed/missing dependencies. It has nine files
(1,487 additions): four new lifted/check modules and five accepted `Accessible` dependencies.
`MorphismProperty.LiftingProperty` itself exists on current upstream, whose corresponding bytes
were separately checked to match canonical, so it need not be copied into the isolated diff. This
is the actual direct closure, not artificial one-file or full-history verification.

## Header failures and final verified source

The ordinary external right check initially had `public section` before a docstring that should
be immediately after the imports, and lacked the standard copyright block. Builds failed at the
module-docstring requirement even though plain ordinary elaboration had passed.
`dd702d8fd3` inserted doc text but placed it before `namespace` while still after `public section`;
that failed the same requirement. `a7cd89e046` moves it to the required import/docstring boundary.
`67274c04ab` adds the standard license header. Both former failed receipts are retained:
`wfs-4.1.1-build-failed-receipt.json` and `wfs-4.1.1-build2-failed-receipt.json`, with raw build
logs beside them. Only the final header was then replayed, matching all nine generic and concrete
axiom checks. These are source-header corrections after the mathematical review, not a change in
class scope or factor witnesses.

The authoritative source hash for the final public right check file is
`1d1e26048bf9cd2d9d5c2a2cb204dce6dd59ff6d24616c2f6db53496db060f3c`.
The accepted left main hash is `b8a1cc7244b82c4b4eb294a72c33aa9c87c3fd7ecac6b22d9ea2b9cec2774146`;
its check hash is `bd16fcac6db9d7dbe5ec1d2cf10989d4a32f0fab47e7e8663a93e968fb075cb4`.

## Verification and current remaining work

Final scoped verifier `wfs-4.1.1` at isolated `12eb15a75e7e020a1227216e837823a9616f4ed7`
against upstream `7c1dc625ec854d7320fc94edbe033635cfcdffe3` records
**ALL LOCAL CHECKS PASS**. The [receipt](wfs-4.1.1-receipt.json) has `ok:true`, `complete:true`,
`dirty:false`, exact head/base and nine files. All six stages pass. Build 50s, test 41s and lint 191s.
It checks 185 declarations with zero axiom violations and all 73,929 modules for the module system.
The [actual output](wfs-4.1.1-verify.log) is archived; all nine receipt sources were checked
byte-for-byte against canonical and the isolated working tree. This is a scoped local pass, not
upstream CI or reviewer approval.

The following work has its own pending verifier and is not claimed here: §4.2.4, run `smxt46mha`,
uses the isomorphism-closure relation between map and strictMap and the accepted small-object
argument to prove that right-lifting a small-generated WFS gives the system generated by `I.map F`.
Its group example is deferred rather than silently weakened to an empty generator. §4.2.1–§4.2.3
remain chained to their actual prerequisites; §3.3.2/§4.1.2 are not falsely marked ready.
