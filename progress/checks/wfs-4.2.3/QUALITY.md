# Q1–Q5 audit for WFS §4.2.3

Only two library declarations were added; there are no private helpers or new instances. External
consumer/counterexample files are uncommitted verification artifacts, not library declarations.

## `isAccessibleWFS_leftLifted`

- **Q1 correctness and fidelity: checked.** The canonical roadmap `Suggested.lean` was fetched and
  compared binder by binder. The conclusion is exactly
  `IsAccessibleWFS.{w} (L.inverseImage V) (L.inverseImage V).rlp`; `h` precedes the explicit `V`.
  The proof uses `leftLiftedFactorizationChosen` and its actual middle functor.
- **Q2 duplicate/API search: checked.** `git grep` at the exact base and a name/statement search of
  pinned Mathlib and Tau Ceti found no prior declaration. Web searches for both exact names and for
  `leftLiftedFactorizationChosen` found the roadmap and earlier prerequisite work, not a competing
  implementation. Ceramic returned 502, so the searches were completed with Linkup. Existing
  projection/adjoint, composition-accessibility, and `Arrow.rightFunc` APIs are used directly.
- **Q3 `[Category K]`, `[Category C]`: checked — needed to state it.** Inspection of the signatures
  confirms these are required for `V : K ⥤ C`, the morphism properties, and accessibility classes.
- **Q3 `h : IsAccessibleWFS.{w} L R`: checked.** `Counterexamples.lean` proves
  `left_without_accessible_premise`. With `K = C = Type 0`, `L = R = ⊥`, and `V = 𝟭 _`, local
  presentability and both identity-adjunction instances are synthesized, but the conclusion fails:
  its chosen factorization of `𝟙 PUnit` would give a member of `⊥`.
- **Q3 `[IsLocallyPresentable.{w} K]`: checked.**
  `LocalPresentabilityCounterexample.lean` defines a three-element poset `Three` with two
  incomparable elements below a top. It has no initial object, hence is not locally presentable.
  With `C = Type 0` and `h = isAccessibleWFS_isomorphisms_top`, `emptyConst` is proved left adjoint
  to `topConst`, yet `left_without_source_local_presentability` proves the conclusion false.
- **Q3 `[V.IsLeftAdjoint]`: declined.** This is the exact roadmap direction. The accepted
  `leftLifted_llp_rlp` class identification and chosen lifted factorization specifically require a
  left adjoint; dropping it would require a different transfer theorem rather than this packaging
  result. No stronger unproved claim is made.
- **Q4 section variables: checked.** The exact-base unused-section/argument lint and warning-fatal
  replay pass. The section contains only the intended `K`, `C`, `L`, `R`, `h`, and their universes.
- **Q5 size: checked.** Documentation plus declaration spans 30 lines; theorem plus proof spans 28.
  `long_lines.py` and an independent Python character count pass at the 100-character limit.

## `isAccessibleWFS_rightLifted`

- **Q1 correctness and fidelity: checked.** The canonical signature is matched exactly, including
  `IsAccessibleWFS.{w} (R.inverseImage U).llp (R.inverseImage U)` and `h` before `U`. The witness is
  `rightLiftedFactorizationChosen`, not a previously constructed top package.
- **Q2 duplicate/API search: checked.** The same exact-base, pinned-source, statement, and web
  searches described above found no duplicate. The proof directly uses the accepted projection
  package, adjoint accessibility, functor composition, and `Arrow.leftFunc` accessibility.
- **Q3 `[Category K]`, `[Category C]`: checked — needed to state it.** These categories are used by
  `U : K ⥤ C`, the morphism properties, and local-presentability/accessibility classes themselves.
- **Q3 `h : IsAccessibleWFS.{w} L R`: checked.** `Counterexamples.lean` proves
  `right_without_accessible_premise` with `K = C = Type 0`, `L = R = ⊥`, and `U = 𝟭 _`. All other
  instances hold, but the chosen factorization of `𝟙 PUnit` would require a second factor in `⊥`.
- **Q3 `[IsLocallyPresentable.{w} K]`: checked.** In the opposite of the finite poset above,
  `threeOp_not_locallyPresentable` follows from the absence of a terminal object. The same base
  accessible WFS is available; `unitConst` is proved right adjoint to `initialConst`; and
  `right_without_source_local_presentability` proves that the conclusion fails.
- **Q3 `[U.IsRightAdjoint]`: declined.** This is the exact roadmap direction. The accepted
  `rightLifted_llp_rlp` identification and chosen right-lifted factorization specifically require a
  right adjoint. Removing it would be a new transfer problem, not a weakening of this theorem.
- **Q4 section variables: checked.** Exact-base lint and warning-fatal replay pass with only the
  intended section variables and explicit `include h` needed for the roadmap premise.
- **Q5 size: checked.** Documentation plus declaration spans 30 lines; theorem plus proof spans 28.
  Every source and consumer line is at most 100 characters.

## Change-wide measurements

The committed diff is +94/-3 in two existing files, with no new files. The ordinary-import general
and concrete `Type 0` consumers, both counterexample files, and both new theorem declarations were
replayed successfully on the exact clean committed head. Q1–Q5 were rechecked after the final
module-documentation edits.
