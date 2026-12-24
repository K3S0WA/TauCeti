# MC §3.2.6 — Direction B completion plan for the post-§3.3.5 run

Source: second note of 2026-12-24 on `claude-notes`, commit
`29ecd420af1d37a31a1d9377ac594bef362143f7`. This is a proof in words, **not formalized and not
accepted**. Check every step before use. Resume only after MC §3.3.3, §3.3.4 and §3.3.5, starting
from Direction B WIP `19f8f97619839db9d1c9a7d7820332ad1b5ad56f`, whose seven modules pass a
2,230-job warning-fatal build but lack the final model structure and consumers.

Notation: `L_t X` is the colimit of `X s` over `s < t`; for `f : X ⟶ Y`, the relative latching map
at `t` is `X_t ⊔_{L_t X} L_t Y ⟶ Y_t`. Cofibrations are maps all of whose relative latching maps
are cofibrations; weak equivalences and fibrations are levelwise.

1. **One lifting lemma.** If the relative latching maps of `f` have the left lifting property
   against all `p_t`, then `f` has it against `p`, by induction on `t`. State it for every
   well-ordered set, the empty one included.
2. **Colimits without transfinite composition.** If the relative latching maps of `f` are trivial
   cofibrations, then for a fibration `p : E ⟶ B`, a lift of `colim f` against `p` is, by
   `colim ⊣ const`, a lift of `f` against `const p`, which exists by step 1. So `colim f` is a
   trivial cofibration. Use the same argument for cofibrations and trivial fibrations.
3. Apply step 2 to the restriction of `f` to `{s | s < t}`, which has the same relative latching
   maps: `L_t f` is a trivial cofibration. Then `f_t` is a pushout of `L_t f` followed by the
   relative latching map, so it is one too.
4. **Converse.** Let `f` be a cofibration and levelwise weak equivalence. By strong induction the
   relative latching maps at all `s < t` are trivial, so `L_t f` is a trivial cofibration by step
   2; so is its pushout `X_t ⟶ X_t ⊔_{L_t X} L_t Y`. Two out of three makes the relative latching
   map at `t` trivial. Hence trivial cofibrations are exactly maps whose relative latching maps
   are trivial cofibrations.
5. **Factorization.** By recursion on `t`, factor `X_t ⊔_{L_t X} L_t E ⟶ Y_t` in `C` and call the
   middle object `E_t`. Steps 1 and 4 give both factorizations and both lifting axioms. Limits,
   colimits, two out of three and retracts are levelwise, except retracts of cofibrations: the
   relative latching map of a retract is a retract of the relative latching map. Finish with
   `ModelCategory.mk'`.
6. **Cofibrant objects.** For `X` initial, `L_t X` and `X_t` are initial, so the relative latching
   map of `∅ ⟶ Y` is `L_t Y ⟶ Y_t` up to isomorphism.
7. **Colimits of weak equivalences.** `const` preserves fibrations and trivial fibrations, so
   `colim ⊣ const` is a Quillen adjunction. Brown's lemma—that a left Quillen functor preserves
   weak equivalences between cofibrant objects—gives the last claim, with no separate induction.

Suggested implementation order: steps 1, 2 and 4 with statements fixed first, then step 5, the
model-category instance, and steps 6–7. Require a minimal model-structure-plus-consumer vertical
slice before expanding further helper API; do not repeat the exhausted infrastructure-first
allocation from `smy18c875`.
