# Quality pass — `pr/sub-pushout-product` (WFS §1.2.1)

- **Upstream base:** `42c232351753f8efa24db70069ad189c0c6b22a0`.
- **Exact head:** `6ef4b41dba01556109369c976c2ff2c37110add8`.
- **Files and added lines:** 241 in `CategoryTheory/LiftingProperties/PushoutProduct.lean`.
- **Description.** Defines the morphism property of actual pushout-product corner maps and proves
  universal lifting equivalence between pushout and pullback corners. It derives the two-variable
  closure theorem: if every `I₁`/`I₂` pushout-product corner lies in `K.rlp.llp`, then every
  `I₁.rlp.llp`/`I₂.rlp.llp` corner lies there too, with only the corner-existence assumptions used.
- **Three checks on exact head:** changed-module warning-fatal build (**1,838 jobs**), exact-base
  lint (**35 declarations/13 environment linters/no findings**), and native LocalAxioms
  (**35 declarations/zero violations**). The exact-source warning-fatal replay, actual `long_lines.py`,
  and an ordinary-import consumer for all three principal results also pass. No full verifier or full
  receipt is required.

Quality pass:
- Q1 Mathlib duplicates: checked — the pinned corner structures and parametrized-adjunction lifting
  equivalence are reused. Mathlib has no `ofHoms` pushout-product class or this two-variable `rlp.llp`
  closure theorem under another name.
- Q2 Tau Ceti duplicates, on main and in open PRs: checked — upstream main has no target file or
  declarations. Live exact searches for `hasLiftingProperty_corners_iff` and
  `pushoutProduct_ι_mem_llp_rlp` returned zero with `incomplete_results=false`. Merged #66095 supplies
  only the distinct generic `llp_ι_of_llp_rlp` and `llp_rlp_ι` lemmas used by this development.
- Q3 Hypotheses: checked — `hF` chooses generator pushouts and `hG`/`hH` choose the pullbacks needed
  to state and apply universal corner transposition; where those corners do not exist, the required
  transposition statements cannot be formed, so the witnesses do not follow from adjunction alone.
  The two adjunctions are the actual transposition inputs, and the `I₁`/`I₂` generator and closure
  memberships are the theorem inputs. No global-limit, monoidal, model-category or accessibility
  premise is added.
- Q4 Section variables: checked — category, bifunctor, adjunction, property and corner binders are
  used in their relevant declarations; exact-base unused-section/argument lint passes.
- Q5 Proofs of at most 50 lines: checked — the conservative declaration scan has maximum 40 lines.
  Universal transposition, left/right closure and the property-level and explicit-corner conclusions
  remain separate declarations rather than duplicated square proofs.

Rules 1–24 checklist: no `sorry`, new axiom, `native_decide`, `set_option`, meta code, anonymous
`example`, Consumer/Checks/Examples file, duplicate new file or stacked dependency is included.
The property-level characterization is stated once and the explicit-corner theorem is derived from it;
no anonymous hand-written instance occurs. The file is below 1,250 lines and the branch adds 241 lines.
