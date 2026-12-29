# Review-script leads and dispositions — MC §6.2.3

## `review-initial.log`

Base-versus-base wiring check only. It is not candidate evidence and was not used as a verdict.

## Round 1 — `dfc27d5956a51a9c6bf8982460679c8d0f2f0b67`

- **Missing local-instance docstrings:** actual defect. The four projective and four injective
  model/localization instances in `AccessibleDiagram.lean`, plus
  `isIso_totalRightDerivedUnit_resolution` in `DerivedKan.lean`, were documented. No sibling was
  left undocumented; round two has no such lead.
- **Long local `have` blocks:** actual proof-presentation defect. The structured-arrow block in
  `isHomotopyLeftKanExtension_postcompose_iff` and costructured-arrow dual in
  `isHomotopyRightKanExtension_precompose_iff` were inlined. The final script has no long-proof or
  long-step lead.
- **Public declarations unused on the branch / used only in their own file:** retained. These are
  the requested public universal-property, invariance, transport, derived and replacement APIs,
  not dead scaffolding. `KanConsumer.lean` exercises the required finite/empty-source families;
  `PublicSignatures.lean` and `PublicAPI.lean` additionally cover every nonprivate declaration.
- **Private declarations:** the six derived-composition helpers remain private. They are proof-local
  absolute-derivability installations for this file's derived adjunctions, not an independent public
  replacement hierarchy. Their statements mention this file's localized and total-derived data.
- **Repeated blocks:** the accessible repetitions are the intentionally separate some/every
  quantified statements and their left/right duals. The derived repetitions are local instance
  installations required by the derived-adjunction constructor and its compatibility theorem. No
  standalone theorem was proved twice, so no new public helper was justified.
- **Exposed body:** `restrictionLocalizerMorphism` is intentionally exposed. Candidate arrows and
  ordinary `lan`/`ran` adjunctions must use its underlying restriction functor; the declaration
  docstring records this exception. No other new body is exposed.
- **Other leads:** no import, duplicate-name, silent-unfolding, forbidden-comment, or long-proof
  defect remained after the repairs.

## Manual external-consumer repair before round two evidence

The consumer failure was elaboration order, not a library counterexample or defect. Fully explicit
`@` applications had shifted instance positions. The final proofs use the accessible identity-
replacement criterion with named accessibility arguments. Accessible right criteria take source
`LD` before target `LD'`; generic right transport takes `LB₁ LB₂ LA₁ LA₂`. The right property,
alternative-localization, replacement and empty-source declarations all elaborated after those
corrections. No library statement or proof was changed to accommodate the consumer.

## Round 2 / final — `cfdf2e72630b81767138552d4b9a661333267a6d`

- The `## Files` inventory is nonempty and contains exactly the intended three TauCeti modules.
- The round-one docstring and long-step leads are gone. The final complete criterion pass found no
  unresolved library defect.
- **Public-use leads:** retained for the target-API reason above. External usage, not only branch
  usage, was checked; no claim is made that every helper is already used by another library module.
- **Private and repetition leads:** disposition unchanged after rereading every occurrence. They are
  proof-local derived instances and required quantified/dual statements, not duplicate public facts.
- **Comment-word leads:** ordinary mathematical uses of “target” in source/target diagram and Hom
  target prose. They are not roadmap labels, claims of completion, or forbidden status text.
- **Final mechanical confirmation:** scoped lint checked three modules and 197 declarations with 27
  documentation checks and 13 environment linters; native LocalAxioms checked 199 compiled
  declarations with zero violations; 106 public axiom reports satisfy the three-axiom allowlist;
  112 changed declarations have maximum span 34; all checked source/consumer lines have at most 100
  characters; `git diff --check` passes and HEAD is clean/TauCeti-only.

No base-only output was substituted for candidate review. No publication, full-library build or
verifier, §6.2.4 work, or TauCetiRoadmap#285 action occurred.
