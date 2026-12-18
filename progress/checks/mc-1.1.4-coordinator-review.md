# MC §1.1.4 coordinator review

## Accepted source and argument

The exact 169-line module exports one main theorem,
`HomotopicalAlgebra.weakEquivalence_iff_isIso_map`, over arbitrary source and target
universes:  for every model-category morphism `f` and every localization at the actual weak
equivalences, `WeakEquivalence f ↔ IsIso (L.map f)`. No object-level bifibrancy or other additional
premise appears in its exported signature.

The forward implication is the faithful `weakEquivalence_iff` Prop/class bridge followed by
`Localization.inverts`. For the reverse implication, a genuine cofibrant-resolution square and
then fibrant-resolution square transfer localized invertibility with the correct
`IsIso.of_isIso_comp_right` and `.of_isIso_comp_left` directions. Between bifibrant objects the
localized inverse is represented by a real map g; the two compositions with f are left homotopic
to identities by the fundamental lemma. The private Hovey argument uses the actual
`trivialCofibrations`-then-`fibrations` factorization, Whitehead's left inverse, a covering
homotopy to obtain a strict section, and an explicitly checked retract of a weak equivalence.
Two standard resolution weak-equivalence equivalences then return the result to arbitrary f.
The private conditions do not escape into the public theorem and no §1.1.2 assertion is advertised.

The ordinary consumer proves the generic arbitrary-localizer theorem through a public import and
constructs a genuine local `ModelCategory (Type u)`: all maps are cofibrations and fibrations, weak
equivalences are isomorphisms, and both factorization systems are supplied explicitly. This
realizes a canonical localization example without introducing any global partial instance.

## Coordinator replay and full verifier

The accepted candidate from `smxthn80f/m2` has SHA-256
`36cf0afe4cab7c07111dacc8a34194c0ee598a86592a7e665347cf1642562d99`, exactly reproduced in
the canonical commit `0bcecff8b0ffa9936bec51b457e1a6d1711077b3`. The coordinator independently
ran pinned direct source checking, the focused build (1900 jobs), the generic and concrete
ordinary-import consumer, and the exact signature/#print axiom check. No source, build or consumer
diagnostic remains; the public axioms are exactly `propext`, `Classical.choice` and `Quot.sound`.
Evidence is recorded in [the replay log](mc-1.1.4-replay.log).

The isolated [full receipt](mc-1.1.4-receipt.json) and [verifier log](mc-1.1.4-verify.log) identify
head `91af3e77aa8f01f1722b96bdacb9957e4765243a` against base
`1d6a8ac64b727b6ae196f7180bc4dad2759c9ebc`, with `ok:true`, `complete:true`, `dirty:false`.
Its single source file has 169 additions. All six steps pass: cache-mathlib (5s), cache-tauceti
(34s), build (34s), test (39s) and lint (172s), plus precheck. Nine compiled declarations,
including private supporting declarations, have zero local axiom violations. Lean 4.37.0 and
Mathlib `b19a33db3379...` are unchanged. No external CI or merge-queue result is claimed.

## Independent semantic review and qualifications

The complete [independent semantic audit](mc-1.1.4-interpretation.md) from `smxtipvxa/m2` was
checked and accepted. It finds no semantic discrepancy in statement, lifts, compositions,
resolution transfer, retract construction or the Type example, and provides its own limited
ordinary-import/#check/#print-axioms output.

It explicitly retains **Q5 as `declined`** for the 54-line main proof body. This is not rewritten
here as a Q5 pass. The checked argument is kept rather than undergoing an unnecessary cosmetic
split after passing. Likewise Q2 does not turn two past rate-limited search result statuses into
zero results. Semantic proof review and compilation verification are kept distinct.
