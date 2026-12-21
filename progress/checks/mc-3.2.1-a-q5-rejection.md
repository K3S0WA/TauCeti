# ModelCategories §3.2.1 Direction A — coordinator rejection

Candidate `ad482deaad29986a848e4e4f8e7ac47ee0f05987` (m1, `pr/projective-arrows-spans`)
was replayed from hash-pinned copies of Arrow, Span, Square and Basic on base
`c3f54c2e8b4c61f172fb7429e824067a355e3128`, at Lean 4.38.0-rc2/Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`.

Independent results:

- all four copied modules elaborated with warnings fatal;
- selected `Projective.Basic` build passed **2222 jobs**;
- official native checker audited **261 compiled declarations, zero violations**;
- all 15 principal `#print axioms` reports contain only propext/Classical.choice/Quot.sound;
- source review found the correct arrow source-plus-pushout condition, two span latching maps and
  direct four-latching square construction, with no extra model-category or finite-limit premise.

The candidate was nevertheless rejected on Q5. Exact declaration spans are:

- `Span.hasLiftingProperty`, `Span.lean:120–178`: **59 lines**;
- `Span.factorization`, `Span.lean:179–237`: **59 lines**;
- `Square.hasLiftingProperty`, `Square.lean:159–236`: **78 lines**;
- `Square.factorization`, `Square.lean:237–360`: **124 lines**.

The verdict requested natural documented helper splits without changing statements or latching
orientation. The member could not continue because the swarm model budget was exhausted. The run
therefore ended solved with Direction B accepted, not with A accepted. This was a Q5 rejection,
not a mathematical counterexample or kernel/axiom failure. Coordinator replay evidence is under
`.scratch/coordinator-review-smxxsba81-m1/`.
