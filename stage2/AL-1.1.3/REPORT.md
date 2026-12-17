# AL §1.1.3: products of accessible categories

## Result and checked declarations

The exact deliverable source is `Pi.lean`. It proves, for regular `κ`, a dependent family
`C : I → Type u` of categories, and `hI : HasCardinalLT I κ`, both roadmap conclusions:

* `CategoryTheory.isCardinalAccessibleCategory_pi`
* `CategoryTheory.isCardinalPresentable_pi_iff`

Their full signatures are in `audit.log`; they have precisely the requested universes and premises.
There is no specialization to finite, singleton, non-dependent, or equal Universe indices.

The main public construction/API consists of `Pi.componentCocone`, `Pi.coconeOfComponents`,
their computation lemmas, the colimit identification lemmas, `Pi.generator`,
`Pi.mem_generator_iff`, `Pi.smallGenerator`, and the two product filtered-generator theorems.
The component-cocone API has public point/leg characterization lemmas. The generator API gives
introduction/elimination for membership and its smallness witness. Concrete downstream witnesses
are the product accessibility/presentability theorems and the compiled `Type` examples below.

## Mathematical argument

1. `Pi.isColimitCoconeOfComponents` assembles component colimit cocones with independent
   index, component-object, component-hom, and diagram universes. This generalizes the restricted
   construction in Mathlib's `Limits/Pi.lean`. `Pi.isColimitComponentCocone` identifies the
   components of an existing product colimit by its unique isomorphism to the assembled colimit.
2. For the forward presentability direction, factor each component map and take a common bound
   with `IsCardinalFiltered.max`. For parallel maps, first equalize componentwise and then use
   `IsCardinalFiltered.wideSpan` to obtain one common index arrow. This proves
   `isCardinalPresentable_pi_of_forall`, including arbitrary families of generators.
3. Choose small filtered generators in the components. `Pi.generator` is the explicit family
   indexed by the product of their representative subtypes. Product the component presentations:
   reindex them along the final product projections, use `isCardinalFiltered_pi`, and assemble
   their colimit cocones componentwise. The product index is essentially small because
   `HasCardinalLT.small` makes the original index small at `κ`'s universe.
4. Componentwise presentables therefore form a filtered generator. The reverse direction of the
   presentability iff is not a projector-only assertion: Mathlib identifies a product-presentable
   object with a retract of a componentwise presentable one, and mapping that retract through
   `Pi.eval` proves each component presentable.
5. Product filtered colimits are computed componentwise, and the explicit product generator is
   small, giving product accessibility.

## Required examples and index-bound counterexample

`TypeExamples` compiles the conjunction of both outputs for the **countably infinite** product
`ℕ → Type w` at regular `Cardinal.aleph 1`, and identifies presentability with componentwise
`HasCardinalLT`. A finite index would only test binary/finite product reasoning; it would not
exercise the `HasCardinalLT I κ` bound, so the infinite example is necessary.

`AlephZeroCounterexample.components_presentable_but_product_not` proves that every component of
the constant `PUnit` family over `ℕ` is finitely presentable, but the family itself is not. The
filtered diagram consists of finite-support subfamilies. Its colimit is the constant singleton
family: at coordinate `n`, the singleton stage `{n}` already supports the unique element, and
all stages are subsingletons. If finite presentation factored the identity through a finite stage,
choosing `n` outside that finite support would produce an element of the empty subtype at `n`.
This uses the infinitely supported identity and its comparison into the filtered colimit, not a
cardinality-counting argument.

## Quality pass

### Q1 — Mathlib duplicates

Checked current pinned Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. Source and name
searches found no product accessibility or product presentability theorem. Mathlib's existing
`pi.coconeCompEval`/`pi.coconeOfCoconeCompEval` force the component hom universe and diagram/index
universe to coincide with the index-type universe; the new generalized helpers are required by
the roadmap's independent-universe statement, not renamed copies. All other steps reuse existing
Mathlib results (`IsCardinalPresentable.mk`, filtered common bounds, `final_eval`, retract closure,
and filtered-generator APIs).

### Q2 — Tau Ceti duplicates and open work

Checked local main/history, intentions, remote `tauceti/main` at
`56ba3b759ecb58aa601ae69eb88ca290a115dca3`, and targeted open PR searches. The 54-commit remote
comparison changed no `CategoryTheory/Presentable` file or `CategoryTheory/Limits/Pi.lean`; the
presentable-directory history shows only the nine previously inspected topics. Remote main has no
`Presentable/Pi.lean` or `Presentable/Products.lean`; its `Limits/Pi.lean` concerns limits and
epimorphisms, not this result. See `current-main-search.txt` and `history-search.log`.

GitHub open-PR searches returned zero for `"accessible product"`, one unrelated spectra PR #59133
for `"presentable" "product"`, and two unrelated roadmap citations (#61079 and #56354) for
`"1.1.3"`. No competing implementation was found. `progress/QUEUE.md` assigns this target to this
run. The label checker cannot handle this clause because it has no Suggested declaration; its error
is preserved in `upstream-check.log` and was not treated as a duplicate check. The GitHub code API
required authentication, so the current-main conclusion rests on raw files, commit history/compare,
and targeted PR searches rather than authenticated global code search.

### Q3 — hypotheses

* **Regularity (`Fact κ.IsRegular`): needed to state.** The cardinal-accessibility, cardinal
  presentability, and filtered-generator classes all take it as an instance parameter.
* **Index bound `hI`: kept, with the explicit counterexample above.** At `ℵ₀`, all component
  assumptions hold for the singleton family in `ℕ → Type`, but componentwise description of a
  finitely presentable product object fails. The same object also obstructs the claimed filtered
  generator/presentability statements. This is not an assertion that product accessibility alone
  is equivalent to an index bound.
* **Component presentability in the forward helper: kept.** For a singleton product, `C 0 = Type`,
  κ = `ℵ₀`, and `X 0 = ℕ`, the conclusion is false by `Types.isCardinalPresentable_iff` when the
  component-presentability premise is absent.
* **Component `HasCardinalFilteredColimits` in the two generalized generator/presentability
  helpers: declined.** No isolated counterexample to this strengthening was established. These
  hypotheses are derived from accessibility for the roadmap corollaries; no necessity claim is
  made for the weaker standalone APIs.
* **`hQ : ∀ i, (Q i).IsCardinalFilteredGenerator κ`: kept.** With a singleton index, `Q 0 = ⊥`
  in `Type`, the empty property has no object through which a singleton type can be presented, so
  its product generator is not a filtered generator.
* **`ObjectProperty.Small (Q i)`: dropped from `isCardinalFilteredGenerator_piGenerator`.** It
  was unnecessary and has been removed. It remains only in `smallGenerator`, where the conclusion
  itself asserts smallness. For that instance, dropping smallness of a component admits a large
  discrete category of representatives; dropping index smallness permits the large Boolean-indexed
  product `I → Discrete Bool`, whose representative type is the corresponding large Boolean
  function type.
* **Full component `IsCardinalAccessibleCategory` premises in the roadmap corollaries: declined.**
  No counterexample to removing the combined premises from the exact two-output roadmap statement
  was established. The proof exposes and uses the more precise filtered-colimit and generator APIs;
  it does not claim necessity of the combined class beyond the roadmap formulation.
* **Component colimit existence in the low-level comparison/construction helpers: declined for
  necessity in isolation.** Component colimit proofs are genuinely used to assemble new colimits;
  a one-coordinate product with an arbitrary non-colimit cocone is the direct obstruction to
  dropping those `IsColimit` inputs. The remaining low-level declarations have only structural
  category/hypothesis inputs, or discharge them in their statements.

### Q4 — section variables and unused binders

Checked all 26 `#check @` outputs in `audit.log`. No declaration captures an unused universe,
`κ`, category instance, or section variable. In particular, the illustrative counterexample fixes
its cardinal to `Cardinal.aleph0.{0}` and acquires no ambient universe parameters. The unnecessary
smallness binder noted under Q3 was removed. Final Lean runs emit no unused-variable or other
warnings.

### Q5 — proofs of at most 50 lines

Checked. The longest proof is `isCardinalPresentable_pi_of_forall` at about 40 lines; the product
generator proof is 29 lines and all others are shorter. Each phase has a separate named lemma.

## Verification commands and logs

All runs used pinned Lean 4.37.0 (see `environment.log`), never system Lean. From the member
directory the actual commands were:

```sh
python3 ../../../.skill/tauceti-contribute/scripts/tauceti.py --repo ../../.. \
  lake env lean "$PWD/AL-1.1.3-products/Pi.lean" 2>&1 | \
  tee AL-1.1.3-products/build.log
python3 ../../../.skill/tauceti-contribute/scripts/tauceti.py --repo ../../.. \
  lake env lean "$PWD/AL-1.1.3-products/Audit.lean" 2>&1 | \
  tee AL-1.1.3-products/audit.log
```

Both exited 0. The Lean portion of `build.log` is empty: no warnings or errors; the receipt records
the command and exit 0. `audit.log` likewise records its command and contains all 26 signatures
and all 26 `#print axioms` results. Every result is within exactly `propext`, `Classical.choice`,
and `Quot.sound`. `Pi.lean` has no `sorry`, new axioms, `native_decide`, or `set_option`; all lines
are at most 100 characters, and both `change`s have explanatory comments. The final source SHA-256
is `a06595064b85c928ef4e6a75ca4b14ad83f9ebf8e2b2f6d30bf5f646cc47a6a3`.

No scoped PR verifier/main-checkout build was run: this task forbids main-checkout edits and scoped
verification applies to committed TauCeti-only changes. Thus integration/lake-build status on main
is not claimed. There are no unproved gaps in the requested declarations or required checks.
