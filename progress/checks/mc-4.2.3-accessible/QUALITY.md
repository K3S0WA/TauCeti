# MC §4.2.3 quality pass

checked Q1 — all new declaration names were checked against the pinned Mathlib and upstream-main
Tau Ceti sources; there were no exact-name hits. The three-pullback construction uses the existing
cloven-left/right accessibility and categorical-pullback APIs rather than duplicating them.

checked Q2 — the elementary `PseudoGeneratingData` statement deliberately reuses the programme's
earlier local formulation. There is no duplicate on upstream main. GitHub open-PR searches for
`pseudoGeneratingWeakEquivalences` and `solutionSetConditionAt_of_isAccessible_image` both returned
`total_count: 0` on 2026-12-27. A later submission branch must carry this module once, not also the
old cell-presentation files.

declined Q3 — explicit minimal countermodels were not constructed for every final premise. The
reason for each retained premise is recorded below rather than asserting logical necessity. The
unused `I.IsSmall` and two-out-of-three hypotheses on the elementary inclusion were removed after
the actual unused-argument linter identified them.

checked Q4 — all remaining section variables and instance premises are used. The final theorem's
smallness, two-out-of-three, retract and intersection-stability hypotheses are used by the
small-object saturation, the horizontal-class replacement, or Smith's theorem. No cofibrant-source
premise is present. The elementary inclusion no longer takes the two unused premises.

changed Q5 — every declaration has span at most 40; the actual long-lines tool and `git diff --check`
pass. All `change` steps now have comments. The pre-existing anonymous example was converted to the
named private theorem `discrete_identity_solutionSetCondition`.

## Premise audit

* Local presentability: used for accessible cloven categories and for Smith's theorem. `declined`:
  this is a conditional recognition theorem and no non-locally-presentable countermodel was built.
* `I.IsSmall` and `K.IsSmall`: used for the accessible generated WFS and small-object arguments.
  `declined`: no countermodel with large generating classes was constructed.
* `K ≤ I.rlp.llp`: used to identify the prescribed cofibrations in the saturation step. `declined`:
  no minimal countermodel was constructed; weakening it would change the meaning of the target.
* Two out of three for `W`: used in the reverse horizontal-class replacement and in Smith's theorem.
  `declined`: no minimal countermodel was constructed.
* Retract stability for `W`: used by Smith's theorem and the lifting-closure saturation. `declined`:
  no minimal countermodel was constructed.
* Pushout and transfinite-composition stability of `I.rlp.llp ⊓ W`: used by the same two saturation
  steps. `declined`: no minimal countermodel was constructed.

## Declaration matrix

Q1/Q2 are per declaration. Private implementation declarations are covered by the same searches and
span audit; their data-specific `I`, `K`, `hK`, `hsat` and accessibility witnesses are all used.

| Declaration | Q1 | Q2 | Q3 | Q4 | Q5 |
|---|---|---|---|---|---|
| `PseudoGeneratingData` | checked | checked | n/a | checked | checked (14) |
| `pseudoGeneratingWeakEquivalences` | checked | checked | n/a | checked | checked (8) |
| `PseudoGeneratingData.mem` | checked | checked | n/a | checked | checked (5) |
| `PseudoGeneratingData.exists_square` | checked | checked | n/a | checked | checked (9) |
| `PseudoGeneratingData.ofRLP` | checked | checked | identity horizontals | checked | checked (9) |
| `PseudoGeneratingData.ofCell` | checked | checked | `hf` used for the top cell | checked | checked (19) |
| `rlp_le_pseudoGeneratingWeakEquivalences` | checked | checked | `I.rlp` inclusion checked | checked | checked (6) |
| `transfiniteCompositions_pushouts_le_llp_rlp` | checked | checked | closure premise checked | checked | checked (6) |
| `llp_rlp_transfiniteCompositions_pushouts_le` | checked | checked | closure premise checked | checked | checked (7) |
| `cell_le_pseudoGeneratingWeakEquivalences` | checked | checked | cell premise used | checked | checked (6) |
| `solutionSetConditionAt_of_isAccessible_image` | checked | open PR zero | declined above | checked | checked (26) |
| `solutionSetConditionAt_pseudoGeneratingWeakEquivalences_llp_rlp` | checked | open PR zero | declined above | checked | checked (25) |
| `llp_rlp_le_pseudoGeneratingWeakEquivalences` | checked | checked | declined above; unused premises removed | checked | checked (18) |
| `pseudoGeneratingWeakEquivalences_eq_llp_rlp` | checked | checked | declined above | checked | checked (37) |
| `exists_modelCategory_of_pseudoGenerating` | checked | open PR zero | declined above | checked | checked (40) |
| `discrete_identity_solutionSetCondition` | checked | renamed existing example | n/a | checked | checked (5) |

Build, replay, lint and axiom results are recorded in `REVIEW.md` and the logs beside this file.
