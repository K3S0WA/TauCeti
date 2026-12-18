# WFS §3.3.3 coordinator review

## Exact left construction

The roadmap asks for a cloven-L structure on the composite of `(f,s)` and g in L, together with
`(𝟙,g)` as a cloven-L morphism. The accepted `ClovenComposition.lean` has the only expected
mathematical premises: explicit `F : FunctorialFactorizationData L R`, the existing
`[IsWeakFactorizationSystem L R]`, `A : ClovL F`, a composable g, and `hg : L g`.

`compSquare` is exactly `(𝟙 A.obj.left, g)` to `Arrow.mk (A.obj.hom ≫ g)`.
`compLiftSquare` has top `sectionMap A ≫ F.Z.map (compSquare A g)`, left g, right the composite's
second factor, and bottom identity. This is the precise square in GKR Lemma 2.12, consulted at
<https://arxiv.org/html/1802.09889v1>, not the naive guess using only the composite's first factor.
The chosen lift uses `hasLiftingProperty_of_wfs g _ hg (F.hp _)`. Its upper and lower triangles are
public; `hom_compSection` uses them with factor naturality to obtain the remaining cloven equation.
`compClovL` packages the exact two equations, and `compClovLMor` uses `ClovL.homMk` to produce the
actual `A ⟶ compClovL` morphism with underlying square `(𝟙,g)`. No cloven structure on g,
accessibility, AWFS, cardinal, or endpoint-presentability premise was added.

Q3: dropping the WFS or hg weakens the lifting input used explicitly to build the diagonal, so
further deletion is **declined**, not asserted necessary from an unmore-general theorem. Candidate
proofs do not discard any such premise in the statement.

The public computation API covers object, stored section, first/second underlying structure and
forgetful values, lift map and both morphism components. The Bool identity, section `𝟙 Bool`, and
public hom/forget/naturality examples establish non-vacuity of the named construction.

## Exact right construction and dual-orientation correction

A coordinator auxiliary prompt initially described the dual morphism in the wrong direction. This
is recorded as mistake 79, not silently used as a faithfulness criterion. Direct reversal of the
left statement in the opposite category gives the accepted implementation's orientation:

```lean
ClovR.comp F B f hf : ClovR F
ClovR.compHom F B f hf : ClovR.comp F B f hf ⟶ B
```

Its square is `(f, 𝟙 B.obj.right)`, **from** `Arrow.mk (f ≫ B.obj.hom)` **to** `B.obj`.
It is not a morphism from the first factor or from B to the composite.

The lifting square has left map the first factor of `f ≫ B.obj.hom`, right map the raw `f`,
top identity, and bottom `F.Z.map φ ≫ retractionMap B`. The hf : R f and WFS premises supply the
actual lift. The left triangle is exactly the first cloven-right equation; associativity,
`retractionMap_hom`, and second-factor naturality give the second. Compatibility of `compHom`
follows from the right lift triangle. No cloven structure on f itself, transport, extra cardinal,
or accessibility condition is required.

The formal Q3 counterexamples contain only allowed axioms and use identity-right factorization:
`q : Bool ⟶ PUnit` is not an isomorphism and does not carry a cloven retraction in the specified
identity-right examples. Dropping hf keeps the `(⊤, isomorphisms)` WFS but removes f from R;
dropping the WFS relabels the two classes to `(⊤, ⊤)`, which is proved not to be a WFS. These are
separate negative examples from the accepted isomorphisms/top positive witness, not a hidden
change of the generic theorem.

The concrete check uses identity on Bool with the nonidentity Bool→PUnit right-cloven object.
It computes retraction `𝟙 Bool`, the object/structure/forgetful formulas, both morphism
components, both cloven equations, and compatibility. Existing helper examples have identity or
simple identity retractions, but this exercise genuinely contains a nonidentity arrow.

The greater coproduct-injection/split-surjection classification from README Checks is **deferred**.
These exact composition constructions are not substitutes for that wider classification claim.

## Independent replay and projections

For the left direction I checked all ten inherited sources byte-identical to canonical, rebuilt
those accepted modules plus the generic and concrete candidates using the pinned toolchain, and
ran all 33 external axiom reports. They contain only `propext`, `Classical.choice`, and
`Quot.sound`. Both actual candidate sources and the final ordinary-import computations passed.

For the right direction an initial replay checked 28 axiom reports, but the member later added
`compLiftStruct_l`. This newer revision was **not** accepted based on the earlier hash. I rebuilt
the exact final source (SHA-256
`0fee873a2db9f745ad5fa7eea01247edf63d4fc16cf4ea11aa1d5430fbdc7d47`),
the projection and generic signatures, the canonicalization of the public identity checks, and
formal Q3 examples. A separate final audit of **37** generic/concrete declarations has only the
permitted axioms. This is the source accepted and integrated as `f379e36196`. Core `Cloven` and
its accepted eight other base sources remain unchanged and separately verified.

`smxt2g3g0` ended solved with two independently judged directions, not a single generic class
existence claim without morphisms. No roadmap-process source text was copied. Both direction
reports and their retained elaboration failures were inspected; failed draft error-recovery
axiom outputs are not accepted proof evidence.

## Canonical-check packaging and failed builds

The accepted left core is `b2b60f1b2b`. The first canonical check module included 33
`#print axioms` commands. Plain focused Lean accepted them, but module build
`dc2c65835916-20261218T142233-6b2c2fp4` failed with `linter.hashCommand`: these commands are not
allowed in `Mathlib`. The correction `8487b6b95f` moves the same 33 reports to a separate scratch
audit and leaves all mathematical examples, with no `set_option` suppression. The raw
[failed build](wfs-3.3.3-left-build-failed.log) and
[receipt](wfs-3.3.3-left-build-failed-receipt.json) are retained.

That movement also dropped the terminator of the outer namespace. Plain Lean again accepted the
end-of-file closure, but the next repository build
`91a9f564e530-20261218T142612-qet8exgy` rejected it. The [second failed build](wfs-3.3.3-left-build2-failed.log)
and [receipt](wfs-3.3.3-left-build2-failed-receipt.json) are independently preserved.
`4882c35bd3` restored that terminator. The next build/test pass found three concrete `simpNF`
warnings in the Bool examples. Their [lint failure](wfs-3.3.3-left-lint-failed.log) and
[receipt](wfs-3.3.3-left-lint-failed-receipt.json) are separate from the two preceding build
failures. `68dac4ac0f` removes only the three counterproductive `[simp]` attributes while retaining
all declarations and proofs. The current canonical check has SHA-256
`69a610b306b88cca44c7eac74b2206fe7284cfab3fe0ba7855394f1c3f37986b`; namespace endings were
counted, and the ordinary checks and 33-report external axiom audit replayed successfully.
The right check module was created with the canonical `module`, `public import`, and namespace
terminator from the outset and contains no hash-command audit block.

Useful output:
- [left external axiom audit](wfs-3.3.3-left-external-axioms.log), all 33 reports;
- [left corrected library checks](wfs-3.3.3-left-library-check.log);
- [right external axiom audit](wfs-3.3.3-right-external-axioms.log), all 37 reports;
- [right Q3 examples](wfs-3.3.3-right-q3.log).

Earlier error-recovery outputs with compiler-inserted sorry axioms are only failure history,
never counted as final axiom results. Canonical files contain genuine computational declarations,
not diagnostic commands concealed in the library.

## Verification scopes and current status

Current upstream is `7c1dc625ec`, merged as `f229309a65`. The left verifier uses twelve accepted
and source-identical modules (2,747 lines) at isolated `fbe80690c1`. Its final retry `jmxt36bvo`
passed build (26s), test (39s), 489 declaration axiom checks with zero violations, and all
73,932 module-system checks in the namespace-repaired retry, but its lint then failed on the
three concrete simp attributes. That third failure is archived separately. The final retry now has a passing
[receipt](wfs-3.3.3-left-receipt.json) with `ok:true`, `complete:true` and `dirty:false`. Its
[actual log](wfs-3.3.3-left-verify.log) printed **ALL LOCAL CHECKS PASS**: build 51s, test 39s,
lint 190s, 489 declarations with zero axiom violations and all 73,932 module-system declarations.
All twelve source files were revalidated byte-for-byte against canonical at the isolated head.

The right composition has a deliberately separate genuine accepted-source closure, also twelve
modules/2,697 lines. It is independent of the new left implementation: both depend on the already
accepted cloven core, not on one another. The two independently needed directions therefore need
not be collapsed into a joint oversized PR batch. After removing the two concrete Bool simp-only
warnings in two Bool-specific simp projection rules, the right canonical check hash is
`77ba13713758af01b2cc91f1779660351c8803a0be33c7c60af927b68800f6a2`. The correction preserves
all equations and computations rather than replacing useful projection lemmas with trivial forms.
The [right scoped receipt](wfs-3.3.3-right-receipt.json) has `ok:true`, `complete:true`,
`dirty:false`, head `2226cd73c6`, base `7c1dc625ec`, and twelve exact files (2,695 additions).
**ALL LOCAL CHECKS PASS**: build 47s, test 39s, lint 188s, 494 declarations with zero axiom
violations and all 73,932 module-system declarations. The [actual output](wfs-3.3.3-right-verify.log)
is archived and the source bytes were revalidated. The earlier right-only lint failure remains in
`wfs-3.3.3-right-lint-failed.*`, not a passing receipt. The same isolated worktree was used in
series, avoiding another large `.lake` buildup. Both composition halves are now statement checked.

After this entry was written, §4.1.1 was audited and started as `smxt3a8fx`, exactly two Kimi
members at 200 steps/360 minutes. It includes both inverse-image closure identities and the WFS
consequence given the required pair's HasFactorization, not just the class equalities. That new
work does not depend on §3.3.2's unresolved accessibility prerequisites and is not claimed to be
verified by these composition checks.
