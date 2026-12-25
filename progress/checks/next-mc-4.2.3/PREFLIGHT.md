# MC §4.2.3 preflight — Simpson's pseudo-generating form

- **Source statement.** Let `C` be locally presentable, with small `I` and `K` such that
  `K ≤ I.rlp.llp` and the sources of arrows in **both** `I` and `K` are cofibrant (the initial map
  to each source lies in `I.rlp.llp`). Define `W = pseudoGeneratingWeakEquivalences I K` by: `W f`
  iff there is an arrow morphism `sq : Arrow.mk f ⟶ Arrow.mk f'` with `I.rlp f'` and both
  `sq.left` and `sq.right` in `transfiniteCompositions.{w} (pushouts K)`. Assume `W` has two out of
  three and is retract-stable, and `I.rlp.llp ⊓ W` is stable under pushouts and transfinite
  composition. Construct a combinatorial model structure with weak equivalences `W`, cofibrations
  `I.rlp.llp`, and trivial fibrations `I.rlp`.
- **Source fidelity.** Canonical roadmap `2301c1f8cd05`,
  `ModelCategoryTheory/ModelCategories/README.md:546–563`; original HAL source
  https://hal.science/hal-00449826/document, Simpson Theorem 9.9.7 and PGM1–PGM6. The original
  confirms that both generator families have cofibrant domains. The roadmap asks combinatorial,
  not Simpson's stronger tractable conclusion. Do not add a functorial-factorization hypothesis.
- **Required public API.** Expose named pseudo-generating data and the weak-equivalence predicate
  with introduction/elimination lemmas. Prove `I.rlp ≤ W` using identity horizontal maps. Give a
  named model construction, a small trivial-cofibration generator, class-identification lemmas,
  and the corresponding canonical `IsCombinatorialModel`; an unnamed `∃ M : ModelCategory C` alone
  is insufficient. Do not weaken any PGM hypothesis or hide it in a parallel class.
- **Missing mathematical prerequisites.** The proof also needs Simpson Corollary 8.7.7
  (presentable filtered presentations of cellular maps), Lemma 8.7.8 (natural presentations of
  maps between filtered colimits), and Lemma 9.9.1 (filtered exhaustion preserving `I.rlp`). A
  repository search found no existing implementations. These must be proved as named generic
  prerequisites in canonical modules, not postulated. If the full package cannot stay below 3,000
  added lines, report a precise independent cell-presentation prerequisite split rather than
  weakening the target or exceeding the limit.
- **Direction A — Smith/solution set.** In `../verify-transfinite-projective` on
  `pr/pseudo-generating-model`, follow Simpson Lemma 9.9.1 and Proposition 9.9.3: present every
  pseudo-generating weak equivalence as a filtered colimit of weak equivalences between presentable
  objects, derive `SolutionSetConditionAt W I` from presentability of arrows in `I`, and apply the
  existing Smith construction. Package the chosen model and generator with all required class and
  combinatorial equalities.
- **Direction B — direct Simpson generator.** In `../verify-transfinite-projective-alt` on
  `al/pseudo-generating-model`, follow Simpson's direct Theorem 9.9.4: construct the small set `J`
  from presentable weak equivalences and cofibrant replacements, prove `J.rlp.llp = I.rlp.llp ⊓ W`
  using the cellular induction, then use the existing recognition construction and package the
  combinatorial structure. Do not call Direction A's solution-set shortcut. Corollary 8.7.7 and the
  approximation lemmas still need actual proofs.
- **Existing local APIs.** `MorphismProperty.transfiniteCompositions`, `pushouts`,
  `SmallObject/AccessibleFactorization.lean`, `SolutionSetConditionAt`, `Smith.lean`, and
  `Recognition.lean` are starting points. WFS §1.1.1 only supplies closure monotonicity and is not
  the cell-presentation theorem. Do not cite it as a substitute for Simpson Corollary 8.7.7.
- **Consumers.** Ordinary-import consumers must exercise the PG introduction/elimination API,
  `I.rlp ≤ W`, the named model and combinatorial class equalities. Include a nonidentity concrete
  arrow and a nonempty-generator `Type w` example, ideally `I = K = emptyToUnitMorphismProperty`
  with `W = ⊤`; if a different nonempty example is used, explain why. No anonymous examples.
- **Limits and failure reporting.** New files below 1,250 lines, declarations at most 50
  conservative lines, total below 3,000. No `sorry` in submitted TauCeti sources, new axioms,
  `native_decide`, metaprogramming, `set_option`, or edits outside `TauCeti/`. Preserve exact failed
  attempts and report any missing general theorem explicitly.
- **Ownership/readiness.** Exact open-PR searches for pseudo-generating and Smith/pseudo returned
  zero with `incomplete_results=false`; the broad Simpson search returned only unrelated results.
  Intention search found only our #7256, which explicitly covers MC §4.2.3. Newest upstream
  `5d07c806703200990c3b7c9d464524d2cb4528f6` has no corresponding implementation. #66090 and
  #66097 cover public WFS/SmallObject prerequisites, so no submission branch is prepared.
  ReedyCategories #8241 and TauCetiRoadmap #285 remain excluded.
- **Allocated base.** Both worktrees are clean at
  `6f70fd1947ce2c1362e5d619283a45923d0f8ede`. Lean 4.38.0-rc2, Mathlib
  `3b556f815b813d7d43e156c4ffc2c07abb413ce0`, 16 GiB free. Accepted product-model heads and the
  integrated result are in the verified safety bundle.
- **Checks.** Exact commit/hashes, named builds, warning-fatal replays, actual `long_lines.py`,
  exact-base lint, native LocalAxioms, focused isModule, declaration spans and ordinary-import
  signature/axiom checks. Use `tauceti.py --repo ABSOLUTE_WORKTREE` and absolute consumer paths.
  Check `df` before every build/replay: 15 GiB to start and never below 10 GiB. No full verifier,
  push, PR, issue or comment.
