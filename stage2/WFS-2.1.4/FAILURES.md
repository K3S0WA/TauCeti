# Failed and revised proof states

These are scratch diagnostics, not failures of the final source. The final clean logs are
`accessible-factorization.log` and `accessible-factorization-checks.log`.

## 1. Draft non-vacuity instance was local in the previous module

The first `Outline.lean` run could not see the previous module's local smallness instance:

```text
.ultramath/smxrwra8q/m1/Outline.lean:39:11: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  IsSmall.{w, w, w + 1} emptyToUnitMorphismProperty
```

A local instance was added to the draft. An intermediate reuse of the previous declaration's name
also failed with `has already been declared`; the scratch instance was renamed. The final
`outline.log` contains only the four intentional `declaration uses 'sorry'` warnings.

## 2. Wrong direct application of the comma lemma

The first attempt called `Comma.isCardinalPresentable_mk κ f`. Lean reported:

```text
.ultramath/smxrwra8q/m1/Generalize.lean:27:8: error: Function expected at
  Comma.isCardinalPresentable_mk ?m.37
but this term has type
  IsCardinalPresentable { left := ?m.28, right := ?m.29, hom := ?m.37 } ?m.26
.ultramath/smxrwra8q/m1/Generalize.lean:27:39: error: Application type mismatch: The argument
  κ
has type
  Cardinal.{w}
but is expected to have type
  Functor.obj ?m.24 ?m.28 ⟶ Functor.obj ?m.25 ?m.29
```

The checked call is `Comma.isCardinalPresentable_mk (F₁ := 𝟭 C) (F₂ := 𝟭 C) f`.
The cardinal is implicit, while the two identity functors must be explicit to make the arrow category
the intended comma category by construction.

## 3. `IsCardinalAccessibleCategory C κ` cannot simply be assumed away

The initial mathematical sketch noted that the previous API assumes this class although local
presentability plus endpoint presentability does not imply it. The first drop-in source revision
left some proof details depending on that class. Lean reported, among other goals:

```text
.ultramath/smxrwra8q/m1/AccessibleFactorization.lean:343:6: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  Arrow.leftFunc.IsCardinalAccessible κ
```

and at composition:

```text
.ultramath/smxrwra8q/m1/AccessibleFactorization.lean:428:2: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  (iteration I κ ⋙ Arrow.leftFunc).IsCardinalAccessible κ'
```

This was not repaired with a typeclass-synthesis trick or a new global instance. The proofs now
install the already existing weaker `Comma.fst`/`Comma.snd` instances locally, with comments
explaining why the stronger global `Arrow` instances are unsuitable. The actual theorem uses only
local smallness and `HasColimitsOfSize`, both already available in its setting.

The same first revision also produced the useful unused-section-variable diagnostics for the shrink
and arrow lemmas. Those declarations now have explicit `omit [...] in` boundaries. The arrow lemma
was subsequently weakened from all `w`-sized colimits to `HasCardinalFilteredColimits C κ`.

## 4. Universe inference in the finite example

Before explicitly writing `Cardinal.aleph0.{w}`, the scratch finite theorem/example produced:

```text
.ultramath/smxrwra8q/m1/Generalize.lean:200:8: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  ∀ (f : ↑I.toSet), IsCardinalPresentable (↑f).left Cardinal.aleph0
.ultramath/smxrwra8q/m1/Generalize.lean:210:5: error: typeclass instance problem is stuck
  Finite ?m.95
.ultramath/smxrwra8q/m1/Generalize.lean:218:0: error: declaration `CategoryTheory.MorphismProperty._example` contains universe level metavariables
```

The final theorem and both concrete endpoint instances pin `Cardinal.aleph0.{w}`. This is the only
change made to solve these errors; no definitions or endpoint objects were altered.

## 5. Ordinary road map check not attempted as a substitute proof

No failed computation of the optional `Type`-specific formula `X ⊔ Y` is claimed. That computation
is explicitly deferred. The two ordinary countermodels described in `REPORT.md` are also explicitly
marked uncompiled; neither is used by the Lean proof.
