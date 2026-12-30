# Review finding dispositions

Final head: `d809336bac9afbdbd87106fc86d6a53694952354`.
Primary source: pull review comment `5093124863`, saved in `thread-5093124863.json/.md`.
The lead script was run after every coherent committed candidate; final output is
`review-candidate-5.log` (also copied to `review-final.log`). Leads are not treated as verdicts.

## Fifteen primary reuse findings

| # | Finding | Final status | Disposition and evidence |
|---|---|---|---|
| 1 | `FactorizationOn` duplicates canonical factorization data | **Adopted** | All data is `CategoryTheory.Factorisation (subsetMap φ s)` with `mid`, `ι`, `π`, `ι_π`; only the namespace and interval-specific operations remain. External consumer: `canonical_factorisation`. |
| 2 | `LiftOn` duplicates `CommSq.LiftStruct` | **Adopted** | `restrictedSquare` uses `Functor.map_commSq`; all lifts use the canonical `LiftStruct` fields and extensionality. External consumers: `canonical_lift_left/right`. |
| 3 | `prefixSection` duplicates section precomposition | **Adopted** | `prefixFactorization` uses `F.op.sectionsPrecomp x`; the redundant restriction lemma is deleted. |
| 4 | Manual interval inclusion and successor order isomorphism | **Adopted** | `iicToIio` uses `Subtype.orderEmbedding`; `iicIioSuccEquiv` uses `Set.orderIsoOfEq` with `Set.Iio_succ_eq_Iic_of_not_isMax`. |
| 5 | Rebuild `iicTopIioEquiv` with `Equiv.subtypeSubtypeEquivSubtype` | **Rejected; explicit order iso retained** | The replacement changed downstream object presentations and caused type/dependent-object failures. `order-cocone-reuse-errors.log` records the actual errors. The separate `topIio` map is still removed. |
| 6 | Build `latchingIndexIioFunctor` with `ObjectProperty.lift` of `Over.lift` | **Rejected; explicit functor retained** | Initial elaboration was followed by `X.obj u.obj.left`/`X.obj s` mismatches, failed `aesop`, and dependent `change`/`rw` failures. See `object-property-lift-reuse-errors.log`. |
| 7 | Make `reindex` bare whiskering; reuse inverse-object equation | **Partly adopted** | The inverse-object equation from Latching is reused. Bare whiskering lost required component reduction and caused failed `change` steps and dependent rewrite motives (`reindex-reuse-errors.log`); the short explicit `reindex` remains. |
| 8 | Reuse canonical cocone operations for `targetCocone` and `newCocone` | **Partly adopted** | `targetCocone = (Cocone.precompose d.π).obj (fixedCocone Y j)` builds successfully (`target-cocone-reuse.log`). Canonical `newCocone` assembly made HEq/component proofs longer and left dependent-object goals (`new-cocone-reuse-errors.log`); the direct cocone remains. |
| 9 | Duplicate interval restrictions and componentwise triangles | **Adopted** | One general `FactorizationOn.restrict` and one general `LiftOn.restrict`; triangles use `congrArg (Functor.whiskerLeft _)` or `congrArg G.map` and functoriality. No parallel interval constructors remain. |
| 10 | Duplicate global and strict-prefix gluing | **Adopted** | One arbitrary-`F` construction per presheaf on `F.op ⋙ presheaf`, evaluated at the top of `F.obj k`; identity and strict-segment inclusion are instantiations. Public component/map API is externally consumed. |
| 11 | `congr_Z_map` duplicates functor congruence | **Adopted** | Projected midpoint map equalities use `Functor.congr_hom (congrArg Factorisation.mid _)`; the duplicate lemma is deleted. |
| 12 | Manual appended-arrow comparison | **Adopted** | `restrict_extend_mid` uses `Arrow.functor_ext` and `arrowMap_ofCocone`; manual transport removal is deleted. |
| 13 | Componentwise target latching-diagram comparison | **Adopted** | `totalTargetLatchingDiagramIso` uses `Functor.isoWhiskerLeft` on `restrictionLTOfCoconeIso`. |
| 14 | Custom pushout comparison and leg lemmas | **Adopted** | `totalCorner` uses `totalStageIsPushout.isoPushout`; its leg proofs use `IsPushout.inl_isoPushout_hom_assoc` and `inr_isoPushout_hom`. `totalRelativeObjIso` is deleted. |
| 15 | Custom relative-latching uniqueness and `hfun` round trip | **Adopted** | `totalI_reedyLeft` rewrites directly with `← eq_relativeLatchingMap (inl_totalCorner …) (inr_totalCorner …)`; both custom declarations are deleted. |

Thus 11 findings are adopted in full, two in part, and two rejected with actual errors. Counting the
independent `targetCocone` and inverse-object-equation successes separately gives 13 retained named
API uses. No rejected experiment is represented in the reports as an adopted replacement.

## Final `review.py` leads

### Imports

- `Latching → Reedy.Pair`: retained as a public import because the latching/relative-latching
  statements and instances expose its declarations.
- `Latching → PrincipalSeg`: retained publicly because exposed strict-prefix restriction/cocone
  statements compute through `Set.principalSegIio`.
- `WeakFactorizationSystem → Factorization.Assembly`: retained publicly so the factorization
  instance is available to an ordinary importer; `ConsumerWellOrder.lean` verifies this inference.
- `Interval → SuccPred`: retained for `iicIioSuccEquiv` and its component equation. The three
  proof-only `CategoryTheory.NatTrans` imports are direct proof dependencies.

### Public declarations with no branch-internal consumer

The restriction object/component equations, interval computation lemmas, latching-diagram
components, `restrictionMap`, and general glue equations are intentional public API. The external
ordinary-import consumer exercises representative members of every required family, including all
four glue component/map equations. `fac_app`, `topI_app_top`, `iicTopLatchingDiagramIso`, and
`congr_π_app` remain public because they are characteristic equations or building blocks of the
interval factorization API, rather than private recursion scaffolding.

### Private declarations and placement

Every listed private declaration was checked against its statement and all siblings. They encode
interval recursion, cocone/latching transport, or one-step assembly and mention this branch's
specialized data. The genuinely general heterogeneous natural-transformation extensionality lemma
is public in the existing `CategoryTheory/NatTrans.lean`, not in a Reedy file. No private helper was
promoted merely to silence the lead, and no general helper was moved into an unrelated roadmap file.

### Silent unfolding and proof length

Candidates 3–5 shortened `inr_totalCorner`, wrapped declarations, and documented every remaining
`change`/definitional `rfl` lead. The final lead section is empty. No declaration exceeds 50 lines;
`declaration-spans-final.log` counts 154 declarations and a maximum span of 49. No `have`/`let`
lead over ten lines remains in the final script output.

### Repeated blocks and comments

- The two Basic corner-leg expressions are the common mathematical statement used by separate
  compatibility proofs, not a duplicated proof to abstract.
- ToLast/FromLast are the required dual directions; their order-case analysis is already shared by
  `lt_or_eq_and_lt_or_eq_of_le_of_le`.
- The repeated `NatTrans.ext` lines in the two canonical lift triangles are routine extensionality,
  not a substantive duplicated argument.
- “Target” in the flagged comments denotes the target of a natural transformation, not a roadmap
  target. All 20 exposure sites have explicit computation reasons in `INTERFACE.md`.

The final script reports no undocumented public declaration, duplicate-name lead, silent-unfolding
lead, or long proof/step.

## Evidence-quality rejection and disposition

The judge confirmed the clean Lean state but rejected three evidence-generation defects. Their
final dispositions are:

1. **Named-argument truncation — repaired.** `reuse_complete.py` no longer uses `text.find(':=')`.
   A lexical scanner ignores nested delimiters, comments, and strings, and recognizes `:=`/`where`
   only at top level; the same splitter handles `have` blocks. All 436 regenerated current-source
   queries self-hit. D148–D151 explicitly assert the complete `ExtendsPrefix (I := I) (J' := J') …`
   statement. The 458-to-436 change removes 22 mislabeled partial `where`-construction fragments;
   all 94 goals, 57 `have` statements, and 57 `have` proof terms remain.
2. **Non-uniform base/open-PR fragments — repaired.** `search_base.py` and
   `search_open_pr_diffs.py` take every main query directly from the fixed complete `S` statement,
   assert query identity, and separately check D060/D143. Base hits are the three unchanged
   `NatTrans` declarations plus generic `: Prop` at D014/D015; neither defining body has a base hit.
3. **Own-PR-only coverage — broadened but externally limited.** A complete 30-page enumeration found
   2,904 open PRs. Public downloads stopped immediately on HTTP 429 after 49 new diffs, with no
   `Retry-After`; adding the existing public #74748 diff gives a 50-PR corpus and leaves 2,854
   explicitly uncovered. All 154 complete statements and two defining bodies were searched over
   source views of the covered diffs. Sixty declarations self-hit in #74748; only generic `: Prop`
   at D014/D015 has non-self statement hits, and neither body has a non-self hit.

`open-pr-search-coverage.json` records exact PR numbers, URLs, hashes, failures, and uncovered PRs.
No exhaustive open-PR or global no-duplicate claim is made. Q2 is `declined` for the exhaustive
open-PR component; the completed current-Mathlib, current-Tau Ceti, and exact-base results remain
checked. No Lean source changed during this repair.
