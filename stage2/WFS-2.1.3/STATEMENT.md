# Direction B: exact target before implementation

Roadmap WeakFactorizationSystems §2.1.3, Rosický, *Accessible model categories*, Remark 4.2(2):

> For `I` small in a locally presentable category there is a functorial factorization for
> `(I.rlp.llp, I.rlp)` whose middle-object functor `Arrow C ⥤ C` is accessible.

There is no Suggested.lean declaration for this clause. The final standalone Lean file will expose
a named construction and the following public conclusions (universe and namespace declarations elided
here only for readability):

```lean
noncomputable def llp_rlpFactorizationData (I : MorphismProperty C)
    [IsLocallyPresentable.{w} C] [I.IsSmall.{w}] :
    MorphismProperty.FunctorialFactorizationData I.rlp.llp I.rlp

 theorem llp_rlpFactorizationData_Z_isAccessible (I : MorphismProperty C)
    [IsLocallyPresentable.{w} C] [I.IsSmall.{w}] :
    (llp_rlpFactorizationData I).Z.IsAccessible.{w}

 theorem exists_llp_rlpFactorizationData_isAccessibleZ (I : MorphismProperty C)
    [IsLocallyPresentable.{w} C] [I.IsSmall.{w}] :
    ∃ F : MorphismProperty.FunctorialFactorizationData I.rlp.llp I.rlp,
      F.Z.IsAccessible.{w}
```

The named data will be the ordinary `SmallObject.functorialFactorizationData` at a named, uniformly
chosen regular cardinal. Supporting lemmas will show its `Z` is accessible at that same cardinal, then
derive `IsAccessible` and the existence corollary.

## Binder-by-binder comparison

* `{C : Type u} [Category.{v} C]`: unchanged ambient category and morphism universe.
* `I : MorphismProperty C`: unchanged generating class, not a type of arrow representatives.
* `[I.IsSmall.{w}]`: unchanged smallness at universe `w`; no large/general-class case is claimed.
* `[IsLocallyPresentable.{w} C]`: unchanged locally presentable assumption at the same universe.
* Conclusion data has exactly type `FunctorialFactorizationData I.rlp.llp I.rlp`; it is not weakened
  to `HasFunctorialFactorization`, a different pair of morphism properties, or a factorization merely
  up to isomorphism.
* The accessibility conclusion is on `F.Z : Arrow C ⥤ C`, not just on `Arrow C`, one endofunctor, or a
  chosen approximation. It is `IsAccessible.{w}`, an existence of a regular cardinal in universe `w`;
  no cofiltered-limit or all-colimits conclusion is added.
* The named construction, its `Z` theorem, and the existential corollary carry no hidden presentability
  or extra lifting hypotheses. Uniform source/target presentability and small-object suitability are
  constructed from the two roadmap assumptions.

Primary source checked at <https://arxiv.org/html/1503.05010v2>, §4, Remark 4.2(2): every cofibrantly
generated WFS in a locally presentable category is accessible; Definition 4.1 makes accessibility mean
existence of a functorial factorization with accessible middle-object functor. The roadmap's proof route
adds the uniform `κ' ≥ κ` refinement, which the supporting cardinal-accessibility theorem will retain.

## Formulation checks and non-vacuity

* Smallness is `I.IsSmall.{w}`, not `Small (Arrow C)` and not an assumption that `I` is represented by a
  literal `Set`. The chosen cardinal construction uses the subtype `I.toSet` only internally.
* Colimits are taken in `C` and pointwise in functor categories. The small-object factorization itself
  remains Mathlib's, so no alternative WFS or weaker cloning of its `hi`/`hp` fields is introduced.
* Non-vacuity witness to include in the Lean file: `C := Type w`, `I := ⊥`. The assumptions are
  non-vacuous, and the factorization's two class fields can be checked directly. A stronger concrete
  roadmap example with generator `∅ ⟶ PUnit` may require substantial new infrastructure and will only be
  included if it reuses existing results cleanly; the roadmap check is otherwise explicitly deferred.
* Q3 counterexample for smallness: the proper class of all maps in `Type (w+1)` is not `IsSmall.{w}`;
  no conclusion is claimed there, even though some unrelated accessible factorization may still exist.
  Local presentability is retained because the proof uses uniform presentability, cocompleteness, and
  accessibility of `Arrow C`; dropping it invalidates this construction, not necessarily every possible
  alternative construction.
* Q1/Q2 duplicate search: pinned Mathlib has `SmallObject.functorialFactorizationData` but no `Z`
  accessibility result or closure API for this construction. GitHub issue/PR searches for
  `small object accessible` and `functorial factorization accessible` found no matching upstream or
  TauCeti public PR. Existing Stage-1 `hasSmallObjectArgument_of_isLocallyPresentable` addresses only
  §2.1.1 and is not a substitute.

Remaining coordinator checks: choose canonical files for the independent general colimit-accessibility
lemmas, integrate by ordinary PRs, run full TauCeti module/environment lint on integrated code, and
verify the stronger roadmap `Type` example if the explicit deferral is retained.
