# ModelCategories §3.3.1 Direction B — coordinator acceptance

Candidate `6d5a6071a2182f24a61fed4d0e66108f7fa5608f` on
`al/properness-over-under`, base `24869322a9108e15c50b3b1279c6d286145f1907`, adds one clean
134-line `TauCeti/AlgebraicTopology/ModelCategory/Proper.lean`. Source SHA-256 is
`8040e22d34aafd14495b6c5bebc861e89d92a066d8945e94e9841081041482a3`.

The class fields match `Suggested.lean` exactly. In particular right properness assumes
`Fibration j` and `WeakEquivalence g` and concludes `WeakEquivalence f`. The opposite theorem uses
`sq.unop` and `sq.op` with the correct leg order in both directions. All four Over/Under instances
apply the reusable map-transfer lemmas to the actual forgetful square maps and underlying class iff
lemmas; their full signatures contain only the intended base properness hypothesis.

Independent coordinator checks at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`:

- hash-pinned copied module elaborated with warnings fatal;
- selected `TauCeti.AlgebraicTopology.ModelCategory.Proper` build passed **2060 jobs**;
- ordinary public-import consumer checked both field eliminations, both opposite directions and all
  four instances;
- official native LocalAxioms checker passed **21 compiled declarations, zero violations**;
- all 11 principal `#print axioms` reports contain only propext/Classical.choice/Quot.sound;
- independent Q5 audit found nine explicit declarations, maximum span **18 lines**;
- the file has 134 lines, no line exceeds 100 columns, and no forbidden construct occurs.

This is local selected-check acceptance, not a full verifier receipt or external CI. Direction A is
still running; delivery selection and full verification wait for its outcome. Coordinator replay is
under `.scratch/coordinator-review-smxxwjlcn-m2/`.
