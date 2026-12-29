# Actual-head review leads and dispositions

## Review commands and inventories

For each continuation candidate `SHA`, the substantive review used the actual candidate followed by
the fixed base, with `TC_REPO` set to the named worktree, `TC_MAIN` to the base, `ML_REPO` to its
pinned Mathlib, and `ML_REV=HEAD`:

```bash
TC_REPO="$W" TC_MAIN=20203270b5bd81abf6627a5193914a2763ce8ed4 \
ML_REPO="$W/.lake/packages/mathlib" ML_REV=HEAD \
python3 "$R/.scratch/note-23-f83d74ab/review.py" \
  SHA 20203270b5bd81abf6627a5193914a2763ce8ed4
```

The logs are:

1. `review-round1-candidate-87fc8a4e4ec9e9659e5b0876ed902feb8e5ded3c.log`, after the nine-file
   current-API repair;
2. `review-round2-candidate-29ac120eea63fbce674f42035c2eac3cc9e1feba.log`, after factoring a
   private span-repair helper;
3. `review-round3-candidate-192d32d83f4f4f8f277da7689f77b3594f26e603.log`, after replacing that
   helper by the final inline proof.

Every `## Files` section is nonempty and lists exactly the expected 19 combined changed files. The
first review had import/re-export leads, the accepted baseline's public/private-use leads, and a
shared-constructor lead. The second added a private `isCofibrant_whiskeringRight` lead. The third
has only the first group again: no new private declaration, silent-unfolding, exposed-body,
long-proof, naming, documentation, or comment-word lead remains.

## The second-round private-helper lead: repaired

`DerivedColimits.isCofibrant_whiskeringRight` was introduced only to restore the main theorem's
50-line bound, but its statement was general enough to raise the public-placement criterion. It was
removed in the third commit rather than defended as private API. The final proof installs
`preservesColimitsOfShape_pempty_of_preservesInitial` and
`whiskeringRight_preservesColimitsOfShape` inline and applies `isCofibrant_iff_of_isInitial` directly.
`isHomotopyColimitCocone_mapCocone` now has span 49 and the final review has no private-helper lead.
No replacement public declaration or characteristic API is needed.

## Nine import/re-export leads

These are script leads about the absence of a declaration name, not proof that an import is unused.
Each was checked in source and against the actual proof/instances.

1. `HomotopySquareConsumer -> DerivedColimitsConsumer`: **accepted inherited public re-export**.
   This was not added by the continuation. The file is a consumer module and publicly re-exports
   the underlying derived-colimit consumer surface; `HomotopySquare` also reaches it through
   `HomotopyColimitsOpposite`. Removing or reshaping that public consumer API is outside the
   mechanical repair boundary.
2. `HomotopySquareConsumer -> Mathlib.AlgebraicTopology.ModelCategory.Opposite`: **accepted
   instance-only dependency**. It supplies the opposite model-category instances used by the
   homotopy-cartesian proof and its weak-equivalence/cofibrancy calculations. The continuation did
   not add this import.
3. `LeftDerived -> Mathlib...DerivabilityStructureCofibrant`: **accepted instance-only dependency**.
   It supplies the cofibrant left derivability structure, resolutions, and connectedness instances
   used by the generic derives/left-derived API. This is the baseline disposition, rechecked.
4. `Projective/Diagram -> TauCeti.CategoryTheory.Presentable.LocallyPresentable`: **accepted
   instance-only dependency**. It provides the limits instances used by the combinatorial projective
   construction. This import is inherited from the accepted base.
5. `Projective/Diagram -> Mathlib.CategoryTheory.Presentable.Presheaf`: **accepted instance-only
   dependency**. It provides functor-category colimit and locally-presentable instances for the
   covariant/contravariant presheaf development. Also inherited and rechecked.
6. `Projective/WellOrder/Model -> Projective.WellOrder.FactorizationAssembly`: **accepted
   instance-only dependency**. The recursive factorization assembly supplies the factorization
   input needed by the two weak factorization systems and `ModelCategory.mk'`; the file's explicit
   lifting proofs alone do not replace that input.
7. `QuillenFibrant -> Brown`: **accepted inherited public dependency**. It exposes the Brown API and
   the fibrant-object homotopy/resolution modules used by the file and its consumers. The repair
   adds only the `CategoryTheory.Functor` open and changes no import.
8. `QuillenFibrantConsumer -> Mathlib.Algebra.Homology.ModelCategory.Injective`: **accepted concrete
   model dependency**. It provides the canonical injective model structure instantiated by
   `canonicalModelCategory`; the other local parent instances are projections of that structure.
9. `QuillenFibrantConsumer -> Mathlib.Algebra.Category.ModuleCat.EnoughInjectives`: **accepted
   instance-only dependency**. It supplies the enough-injectives input needed for that concrete
   bounded-below cochain model structure.

The genuinely new implementation-only import,
`DerivedColimits -> Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory`, was not flagged as
unused: `whiskeringRight_preservesColimitsOfShape` is named explicitly in the final proof. It is a
private `import`, appropriate because it is needed only for proof instances, not public signatures.

## Accepted public-use leads

`isQuillenEquivalence_id_accessibleProjectiveModelCategory_accessibleInjectiveModelCategory` and the
four properness theorems are requested main results, not dead code. The finite and empty ordinary
`Type w` consumer instantiates every one. The two levelwise inclusions and the identity left-Quillen
theorem are also requested public API: they feed the identity/properness proofs and all external
finite/empty consumers. Privatizing them would contradict MC §6.1.4. These seven branch-use leads
are accepted for the same independently checked reasons as in the baseline, and the consumer was
replayed at the final HEAD.

## Accepted private properness leads

`isLeftProper_of_levelwise` and `isRightProper_of_levelwise` remain genuinely diagram-specific
private steps. Each takes a model structure on a diagram category and explicit levelwise class
data, and each is used for the projective and injective results. They are not general Quillen or
arrow infrastructure. No change is indicated by the continuation, and no third private declaration
remains.

## Shared one-line constructor lead

The review groups the line `refine { fibrations_le := ?_, trivialFibrations_le := ?_ }` in
`HomotopyCocartesianPasting`, `HomotopyCocartesianPushout`, and `HomotopySquareConsumer`. This is
the canonical constructor for `CategoryTheory.Functor.IsRightQuillen`, not a substantial repeated
mathematical argument. The surrounding span proofs differ only in their already-existing class
computations. The two private span-adjunction results are not public and cannot be shared without
introducing precisely the new API forbidden by this continuation. **Accepted mechanical API
migration**, with no new helper, import, or theorem added.

## Sibling and defect searches

`reuse-initial.log` searches the full Tau Ceti and pinned Mathlib text for every stale identifier and
current replacement, including the historical bodies of the deleted cofibrancy wrappers.
`reuse-final.log` repeats the current-API and arrow-extensionality searches, records the import graph,
and contains an empty stale-identifier section for all 30 build modules. In particular it checks
`IsRightQuillen.of`, both removed cofibrant-object wrappers, `Adjunction.isQuillen_id`, the old
colimit adjunction projection, and old trivial-(co)fibration calls. Stale files outside the exact
changed-plus-direct-importer closure, including `QuillenBifunctor` and `CofibrantSpanGluing`, were
not used as reasons to expand the bounded task.

The rectangle consumer's unsolved arrow equality was a real build defect. Its final proof uses
`Arrow.ext`, `Arrow.mk_inj`, and `Arrow.hom_ext`; plain `rfl` and an outer-only `mk_inj` were tried
and rejected by Lean. A `simp only` set avoids the flexible-tactic linter. No analogous unsolved goal
remains in the thirty-module build.

## Final complete-pass disposition

- **Correctness:** no statement changed. The eight target statements and all repaired theorem
  directions are preserved. The only mathematical changes are proof terms required by the current
  APIs and the exposed rectangle equality repair.
- **Reuse:** every new call is an existing canonical declaration. No private helper, compatibility
  alias, or duplicated public surface remains.
- **Scope:** 19 combined changed files and exactly 30 changed-plus-direct-importer build modules;
  no unrelated §6.2.x or publication work.
- **Attribution:** no new mathematical source or copied formalization was introduced, so no new
  citation is required.
- **Public interface:** no declaration was added or removed by the continuation; all eight targets
  remain available with their accepted signatures.
- **Generality:** no hypothesis or instance argument changed. The removed helper is absent, and
  `hCof'` plus its target-levelwise use remains explicit.
- **Placement:** no new file or declaration needs a home. The one new private import has a direct
  proof-instance use.
- **Naming:** no declaration or notation was introduced or renamed.
- **Documentation:** no library docstring was changed by the continuation; no stale documentation
  claim was added.
- **Proof quality:** the current structure fields and extensionality lemmas are used directly;
  there is no undocumented new `change`, exposed body, flexible `simp`, or proof over 50 lines.
- **Quality pass:** Q1–Q5 covers all 33 changed declarations, with maximum span 49 and explicit
  hypothesis dispositions. All mechanical checks and axiom audits are recorded in `REPORT.md`.

**Final disposition:** after the third actual-head review and the complete per-criterion pass, no
unresolved defect remains. Script leads were used as inspection prompts, not as approvals; the two
real issues found during the continuation (the over-length proof and private helper) were repaired
and the review was rerun.
