# AccessibleLimits §1.2.4 Direction A — coordinator acceptance

Accepted `3622f4bbb6561370f8ccb8f4366abc280de45c7e` on `pr/equifier-accessible`, based on
`f8605b63ba568fe5c8d610551187a17817eb8a5f`. The sole change is the new 125-line
`TauCeti/CategoryTheory/Presentable/EquifierAccessible.lean`, SHA-256
`04dfbaa9a8b81341d7176e4517f293b7836e5ece1067f695d22b26678aeff11d`.

## Statement and mathematical review

The candidate proves every part of the canonical target under the standing `(κ, λ)` hypotheses with
only `F` preserving κ-presentable objects:

1. `isCardinalAccessibleCategory_equifier` gives κ-accessibility of the equifier's full subcategory.
2. `isCardinalPresentable_equifier_iff` proves `IsCardinalPresentable X κ ↔
   IsCardinalPresentable X.obj κ`, with both directions exercised downstream.
3. `equifier_ι_isCardinalAccessible` and `equifier_ι_preservesColimitsOfShape_ord` prove inclusion
   preservation of κ-filtered colimits and `lam.ord.ToType`-chain colimits respectively.

`equifier_eq_cardinalInd` identifies the equifier with the `cardinalInd` of objects that are both in
it and ambiently κ-presentable. Selected §1.2.3 gives one inclusion by presentable factorization;
§1.2.2 closure under `F`-preserved κ-filtered colimits gives the other. The public §1.1.1 theorems
then give accessibility and the exact presentability equivalence. Inclusion preservation follows
independently from §1.2.2 closure. There is no `G`-presentability or equifier-accessibility premise
and no joint-equifier substitution. Accessibility and the iff remain theorems because `lam` and its
proofs are explicit construction inputs absent from their result types; the two inclusion results
are named instances as required.

## Independent checks

All checks used the exact candidate checkout at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`, with 68 GiB free before the replay.

- Actual TauCetiTools `long_lines.py` passed on both module and consumer.
- Hash-pinned copied source passed warning-fatal elaboration; the **2,770-job** named build passed.
- The ordinary-import consumer tested accessibility, both directions of presentability, arbitrary
  small κ-filtered preservation, `lam`-chain preservation, and `equifier φ φ` non-vacuity.
- All five public declarations have principal axiom reports containing only `propext`,
  `Classical.choice`, and `Quot.sound`. Native LocalAxioms checked **6 declarations, zero violations**.
- The one-file TauCeti-only diff is clean and passes `git diff --check`. The coordinator counted six
  declarations with maximum raw span **21**, maximum source width **95**, and no forbidden construct.

This is selected local acceptance, not full verification, integration, delivery selection or
external CI. Direction B remains active in `smxz502v1`. No full verifier, push, PR, issue, comment,
or publication is claimed. Accepted at 2026-12-22T20:27:46Z.
