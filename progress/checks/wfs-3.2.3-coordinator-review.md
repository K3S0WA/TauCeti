# WFS §3.2.3 coordinator review

## Scope and mathematical source

Roadmap `ModelCategoryTheory/WeakFactorizationSystems/README.md` §3.2.3 asks for stability of
accessible weak factorization systems under small products and passage to `Over X` and `Under X`.
The accepted `IsAccessibleWFS` remains the triple of local presentability, an actual weak
factorization system, and an existential functorial factorization whose actual middle-object
functor is accessible. All three clauses were checked in each implementation. No extra generating
set, endpoint-presentability, factorization parameter, AWFS or public-cardinal premise was added.

Proof run `smxt082sn` used two Kimi members. The product and slice submissions were separately
accepted only after fresh compilations from their submitted text, not from member-produced oleans.
The run ended solved with two accepted implementations. This review is not an upstream review or
external CI result.

## Products (accepted m2 source)

`c25443068d` adds `CategoryTheory.Arrow.pi : Arrow (∀ i, C i) ⥤ ∀ i, Arrow (C i)`, with
component formulas and explicit full, faithful, essentially surjective and equivalence instances.
It does not identify those two categories definitionally.

`3a3fa44785` adds `piFactorizationData`, whose actual middle functor is
`Arrow.pi ⋙ Functor.pi (fun i => (F i).Z)`. Its WFS proof assembles component lifts and applies
component retract closure through the evaluation functors. The main result is
`isAccessibleWFS_pi [Small.{w} I] (h : ∀ i, IsAccessibleWFS.{w} (L i) (R i)) :
IsAccessibleWFS.{w} (MorphismProperty.pi L) (MorphismProperty.pi R)`. Here `I : Type t`; its
smallness is relative to `w`, and therefore is not a hidden `I : Type w` restriction. A local
regular cardinal uniformizes category and factor accessibility and bounds the index. Product
presentability consumes the accepted `Presentable/Pi` generator construction; the addition
`Functor.isCardinalAccessible_pi` is placed there rather than in the WFS-specific module.

The public Fin-2/Type-w corollary rewrites `pi_isomorphisms` and `pi_top` before applying the
general theorem. `boolUnitTwoFactorization` puts the nonidentity `Bool ⟶ PUnit` map in both
coordinates, computes middle `Bool`, identity first factor, original second factor and both class
proofs. An additional ordinary-import coordinator check proves its `fac` equality and evaluates
that composition at either coordinate. So the factorization is observed on nonempty data, not only
through an existential projection or an empty index.

Q3: `declined` as a necessity claim for component WFS, local presentability, accessible middle
functors, or index smallness. They state the required source scope and this construction's inputs;
no converse or large-product failure is asserted. The retained `components_presentable_but_product_not`
counterexample demonstrates why arbitrarily replacing the small-index accessibility construction
by coordinatewise `ℵ₀` presentability is invalid. Product Q3 does not claim it is a counterexample
to every conceivable large-product theorem.

Independent replay compiled the four needed sources on the pinned toolchain, followed by ordinary
`Checks.lean`. A separate audit of all 37 new/changed public declarations in these three modules
found only `propext`, `Classical.choice`, `Quot.sound`. SHA-256 is `cc03f7ab…cce` for
`Comma/Pi.lean`, `abefa0fe…968` for `Presentable/Pi.lean`, and `cc38c945…72b` for
`Accessible/Pi.lean` (full values below). Earlier malformed-example diagnostics are retained under
`.ultramath/smxt082sn/m2/`; the final replay included `pi_isomorphisms`, `pi_top`,
`boolUnitArrowTwo`, and `boolUnitTwoFactorization`.

## Over and Under (accepted m1 source)

Canonical commit `eb5193577e` proves both
`isAccessibleWFS_over (h : IsAccessibleWFS.{w} L R) (X : C)` and the corresponding Under theorem
at the same classes `L.over/R.over` and `L.under/R.under`. These have no additional premises beyond
the ordinary category parameters, `h`, and `X`.

The map data are direct: Over has underlying middle `d.Z`, structure `d.p ≫ B.hom`, first factor
`d.i` and second factor `d.p`; Under has middle `d.Z`, structure `A.hom ≫ d.i`, and corresponding
underlying factors. Their named functorial forms `overFactorizationData`/`underFactorizationData`
have definitional agreement with those map forms. The actual middle functors are accessible by
comma-colimit reflection after a proof-local uniformization of the relevant forgetful functor and
`F.Z`. The Under proof uses the connected filtered cocone `isColimitConstCocone`, not an incorrect
accessibility assumption on a constant `X` diagram. WFS classes retain `llp/rlp` retract closure and
Mathlib slice lifting; local presentability combines slice accessibility and cocompleteness.

Type-w Over-PUnit and Under-PEmpty corollaries check the generic theorems without `import all`.
`AccessibleWFSSliceChecks` factors the nonidentity `Bool ⟶ PUnit` map in both slice categories:
underlying middle `Bool`, identity first factor, original second factor, composition, and exact
map/functorial agreement are public. These examples do not discard the structure-map laws.

Q3: the three input accessible-WFS conjuncts are retained for their respective parts of the target;
none is claimed mathematically necessary in the converse direction. The auxiliary accessibility
lemmas use only accessibility of `C` and the actual input middle functor. Cardinals are proof-local.
No assertion of necessity, arbitrary forgetful-functor transport or hidden presentability of `X`
is made.

Independent pinned replay recompiled the slice candidate, ordinary `Downstream.lean`, and the full
axiom file. All 54 public slice declarations use only `propext`, `Classical.choice`, `Quot.sound`.
The source SHA-256 is `a5565eeedd8e199409fa78ffc218b14ebdb6a4da79ff2cd7bf188da31cc522`.

## Scoped lint corrections

The first verifier run `jmxt1dwhb` was launched at the head shown below and passed build, test,
323 declaration axiom checks and module-system for 73,930 modules, but its lint failed after 181s.
It emitted one `simpNF` warning for `piFactorizationData_Z_obj` and three unused-private-instance
warnings: target accessibility in `isCardinalAccessible_mapArrow`, and arrow-category
accessibility in each of `isCardinalAccessible_overZ` and `isCardinalAccessible_underZ`.
Its [failed log](wfs-3.2.3-lint-failed.log) and [receipt](wfs-3.2.3-lint-failed-receipt.json) are
preserved separately; `complete:true` there describes process completion, not a passing check.

The product formula was retained exactly, with only its redundant `[simp]` attribute removed
(`096efd2236`). This avoids turning the named projection formula into a reflexive tautology merely
to satisfy `simpNF`. The three unused premises and the now-discarded local arrow-accessibility
witnesses were removed (`23cef5fa17`). All changes to private statements were genuine deletions
of unused hypotheses, not relocation into main public statements. Both correction commits were
replayed independently; all 37 product and 54 slice public-declaration axiom checks remain clean,
and every ordinary-import example still compiles.

The authoritative corrected SHA-256 values are:

```text
214642a0f9dc1e6b2547ba06dbc14c909a680dea4d784221f989186e808ae4d9  TauCeti/CategoryTheory/MorphismProperty/Accessible/Pi.lean
cba4499f56d619e9080e3312cebd07b00584610ca960103e94bee76e94073dc2  TauCeti/CategoryTheory/MorphismProperty/Accessible/Comma.lean
```

The second verifier retry also found the analogous unused base-C premises in the private slice
helpers. Its [failed log](wfs-3.2.3-lint2-failed.log) and
[receipt](wfs-3.2.3-lint2-failed-receipt.json) remain separate from the first failure and the
eventual pass. After the source-level unused-argument proof, `80fa17bb75` deletes those premises
and their discarded witnesses; the generic public signatures and all 54 axiom reports were
replayed before committing.

Final verifier `jmxt1xpt5` runs at isolated `3228a0bca6db391cce6dfd9f1118ff973d1bc8fc`
against `ee9a02b7a0`. Its [validated receipt](wfs-3.2.3-receipt.json) and
[actual verify log](wfs-3.2.3-verify.log) report **ALL LOCAL CHECKS PASS**: build 42s,
test 40s, lint 198s, nine files/2,337 added lines, 323 declarations with zero axiom violations,
and all 73,930 modules opting into the module system. The receipt has `ok:true`, `complete:true`,
`dirty:false` and exactly the stated head/base/file set. The receipt-head bytes were rechecked
against canonical and the isolated working tree for all nine files. This is the passing scoped
local result that closes the previous pending statuses.

Upstream subsequently became `7c1dc625ec854d7320fc94edbe033635cfcdffe3`, merged as `f229309a65`
with no WFS/category-file change. The receipt is local verification at its recorded base, not
external CI or a new-HEAD CI run.

## Initial isolated scope and superseded pending stages

A fresh upstream fetch again returned `ee9a02b7a0`. Complete retry `jmxt1olkb` uses isolated head
`5abffcb13d`, whose nine source files were checked byte-identically against the corrected
canonical tree. Its result is pending at this revision of the review; the pre-correction focused
replay below remains audit evidence, never a substitute for the complete corrected receipt.

## Source identity and final verification boundary

The canonical sources match the reviewed hashes. Exact full values are:

```text
cc03f7ab3ca2c96080a0a2445557ec6e983251a56fb43ecba47c03b851be2cce  TauCeti/CategoryTheory/Comma/Pi.lean
abefa0fe559e134b3c4a597a78711013da98ba4264921dd8ec40dae323f8d968  TauCeti/CategoryTheory/Presentable/Pi.lean
cc38c9457e57a0350be5da0a80d9b32da42c110e5be3babbbc81d4b57b63172b  TauCeti/CategoryTheory/MorphismProperty/Accessible/Pi.lean
a5565eeedd8e199409fa78ffc218b14ebdb6a4da79ff2cd7bf188da31cc522  TauCeti/CategoryTheory/MorphismProperty/Accessible/Comma.lean
```

Upstream was refetched after integration and remained
`ee9a02b7a01f6109b956246654c114c3b071e632`; no further merge was needed. Both pinned cache
refreshes succeeded. The isolated head is `ee711686461b` against that upstream, with exactly
nine files: the four §3.2.3 targets, four accepted small-object/accessible-colimit dependencies,
and accepted `Presentable/Pi.lean`. It includes no programme record file. Canonical, committed
isolated-head, and verifier working sources were checked byte-for-byte. This is the actual direct
dependency closure, not the failed 72-file history precheck and not a false one-file reduction.

Scoped verifier job `jmxt1dwhb` is responsible for the final repository-shaped build, test, lint,
module-system and axiom scope. At the time of this focused review its result was **pending**; no
passing complete receipt is claimed here. Only a real receipt with `ok:true`, `complete:true`,
`dirty:false`, correct head/base and the actual `ALL LOCAL CHECKS PASS` output can close that gap.
The focused replay is separate from any eventual full scoped result.

The rejected/earlier member formulations and the initial coordinator overlay mistake are retained
as failures, not accepted outputs. The coordinator initially exported an overlay `LEAN_PATH` before
calling the pinned wrapper; that wrapper discards inherited `LEAN_PATH`, so the downstream lookup
fell back to the root artifact tree and did not find the new child module. Running
`lake env env LEAN_PATH="$overlay:$LEAN_PATH"` (or the corresponding shell inside `lake env`) gave
the intended path. No theorem was changed to work around that setup error.
