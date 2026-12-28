# Q1–Q5 quality pass

Scope: commit `7d9d0dfa324a1daac2ba541ac18d5f6905f4a689`, base
`074ca4f3348c5b9b68238b868109830d94e4485d`. The only library declaration added is
`HomotopicalAlgebra.exists_accessible_leftInduced_of_cylinder`; no private helper or instance was
added to TauCeti. The verification-only consumer declarations are audited separately below.

## Q1 — Mathlib duplicates

checked — Searched `/opt/mathlib/Mathlib` and the pinned TauCeti tree by the exact proposed name
and by the statements involving accessible left-induced structures and cylinders. No duplicate was
found. The proof reuses Mathlib/TauCeti's existing `cylinder_acyclicity` and
`exists_accessible_leftInduced_iff` rather than reproving either. The naming and construction were
compared with the parallel `exists_rightInduced_of_pathObject`; that earlier path-object target is
unchanged.

## Q2 — TauCeti duplicates and open PRs

checked — Searched all pinned TauCeti sources for the exact name and statement patterns. GitHub's
public API was searched on 2026-12-28 for open PRs matching `cylinder accessible`,
`AccessibleInduced`, and `"induced model"` in `TauCetiProject/TauCeti`. The first two returned no
results. The broader search returned only unrelated #70398 (projective structures on diagrams) and
#67896 (scalar actions); neither contains this corollary. No new declaration or open-PR collision
was found.

## Q3 — hypotheses and instances

declined — No hypothesis was silently removed or strengthened. The following per-argument audit
records the exact reason for retaining each argument; where no independent counterexample was
constructed, the line is explicitly `declined`, not `checked`.

### `exists_accessible_leftInduced_of_cylinder`

- `[Category M]`: declined — structural input needed to state `V : K ⥤ M` and the morphism
  properties; this is not an additional mathematical hypothesis.
- `[ModelCategory M]`: declined — structural input for `IsAccessibleModel M`, its two weak
  factorization systems, and the displayed weak-equivalence/cofibration classes.
- `[IsAccessibleModel.{w} M]`: declined — no independent counterexample constructed; it is the
  exact roadmap premise and supplies both accessible WFSs used by
  `exists_accessible_leftInduced_iff` to construct factorizations and accessibility of `MK`.
- `[Category K]`: declined — structural input needed to state objects, morphisms, `V`, and `MK`.
- `[IsLocallyPresentable.{w} K]`: declined — no independent counterexample constructed; it is the
  exact roadmap premise and is required by the accessible-induced equivalence. It also constructs
  the initial object and binary coproducts, so separate instances would be redundant.
- `[V.IsLeftAdjoint]`: declined — no independent counterexample constructed; the cylinder argument
  uses preservation of the initial object, and accessible left-lifting uses the left-adjoint API.
- `Q`, `ε`, `Cyl`, `j`, `π`: checked — these are construction data, not hypotheses or instances;
  their types and quantifier scopes are verbatim those of `cylinder_acyclicity`.
- `hε`: declined — no independent counterexample constructed; retained as the exact replacement
  acyclicity premise, used to identify `V.map (ε X)` and the final composite as weak equivalences.
- `hcof`: declined — no independent counterexample constructed; retained as the exact replacement
  cofibrancy premise, used for the first lift from `initial.to (Q Y)`.
- `hQ`: declined — no independent counterexample constructed; retained as the exact non-functorial
  compatibility premise, used to form the second cylinder square and the final two-out-of-six
  argument.
- `hfac`: declined — no independent counterexample constructed; retained as the exact fold
  factorization, used to prove that both coproduct legs are sections of `π X`.
- `hj`: declined — no independent counterexample constructed; retained as the exact cylinder
  cofibration premise, used to obtain the second lift from the RLP hypothesis.
- `hπ`: declined — no independent counterexample constructed; retained as the exact cylinder weak
  equivalence premise, used to make both cylinder legs weak equivalences.

### `CylinderConsumer.accessible_leftInduced_consumer`

This verification-only declaration repeats the principal signature to test ordinary-import use.
Its `Category`, `ModelCategory`, `IsAccessibleModel`, `IsLocallyPresentable`, and `IsLeftAdjoint`
arguments are each `declined` for the respective structural or accessible-lifting reason above.
Its `hε`, `hcof`, `hQ`, `hfac`, `hj`, and `hπ` are each `declined` for the respective first-lift,
second-lift, compatibility, section, or two-out-of-six reason above. The five data arguments are
`checked` as data. No extra premise was introduced.

### Type 0 consumer declarations

- `typeModelCategoryInstance`: checked — no hypotheses; it is the existing concrete
  empty-generator structure on `Type 0`.
- `typeAccessibleModelInstance`: checked — no additional hypotheses; it uses the existing
  accessibility theorem for that concrete structure.
- `idIsLeftAdjoint`: checked — no hypotheses; the witness is the identity adjunction.
- `typeZero_accessible_leftInduced`: checked — no hypotheses or section variables. It constructs
  all replacement and cylinder inputs: every `Q X` is the initial type, `Cyl X = Q X ⨿ Q X`,
  `j X = 𝟙 _`, and `π X = codiag (Q X)`. Initiality proves compatibility and cofibrancy; in the
  empty-generator model structure identities are cofibrations and every map is a weak equivalence.

No preorder/partial-order generalization is applicable to any declaration.

## Q4 — section variables and universe use

checked — The principal declaration uses `w` for both accessibility/presentability and independent
category/object universes for `M` and `K`. Every variable and instance occurs in the statement.
The general consumer has the same universe scope. The concrete consumer instantiates everything at
`Type 0` with no universe inflation. Existing section variables and all pre-existing declarations
are unchanged.

## Q5 — declaration spans and line lengths

checked — `declaration_spans.py` reports spans 27, 24, 30, 35, **19**, 17, and 16 lines for the
seven library declarations (maximum 35). The general consumer span is 19; all concrete consumer
spans are at most 34. `long_lines.py` reports no violations, and an independent Unicode character
count gives a maximum of 99 characters in the library file. No declaration exceeds 50 lines and no
line exceeds 100 characters.
