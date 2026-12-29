# MC §6.2.1 declaration-specific quality pass

## Round 1 — candidate `8111ce376f0118f5b95c0583529f339653a5259b`

The actual searches are in `reuse-initial.log` and `reuse-round1.log`; spans are in
`declaration-spans-round1.log`. There are four new declarations and no new private declaration.
No existing declaration's mathematical statement or proof changed.

### `isQuillen_lanAdjunction_accessibleProjectiveModelCategory`

- Q1: **checked** — searched full Mathlib for `lanAdjunction` with `IsQuillen`, right-Quillen
  whiskering, the projective fibration/trivial-fibration equations, and the component lemmas. No
  replacement exists; the located adjunction and lemmas are used directly.
- Q2: **checked** — searched all TauCeti source, including private declarations and the dual
  right-Kan form. Only the new result has this statement; the proof uses the existing class
  equations and Quillen criterion rather than a parallel development.
- Q3: **declined** — retained `SmallCategory D`, `SmallCategory D'`, `Category M`,
  `ModelCategory M`, `hM : IsAccessibleModel.{w} M`, `hM' : IsAccessibleModel.{w'} M`, and
  `[∀ X : D ⥤ M, f.HasLeftKanExtension X]`. The first six form the two explicit named model
  structures and the last forms `f.lanAdjunction M`; no checked counterexample was supplied. No
  additional preservation hypothesis is present.
- Q4: **checked** — `w`, `w'`, `v`, and `u` occur independently; `v'` and `u'` are not leaked
  from the later section. Every section variable is used in the signature or its named structure.
- Q5: **checked** — declaration span 28 (at most 50); maximum source line 100 characters.

### `isQuillen_ranAdjunction_accessibleInjectiveModelCategory`

- Q1: **checked** — searched full Mathlib for `ranAdjunction` with `IsQuillen`, left-Quillen
  whiskering, and the injective cofibration/trivial-cofibration equations. No replacement exists;
  the existing adjunction, equations, and left-Quillen criterion are reused.
- Q2: **checked** — searched all TauCeti source and the dual left-Kan form. No duplicate was
  found; no new helper declaration was introduced.
- Q3: **declined** — retained both small-category instances, the base category and model
  structure, both accessibility instances at their respective index levels, and
  `[∀ X : D ⥤ M, f.HasRightKanExtension X]`. These form the explicit source/target structures and
  `f.ranAdjunction M`; no checked counterexample was supplied.
- Q4: **checked** — independent `w` and `w'` are retained; every section variable is used and no
  base-postcomposition universe leaks into this declaration.
- Q5: **checked** — declaration span 35; maximum source line 100 characters.

### `isQuillen_whiskerRight_accessibleProjectiveModelCategory`

- Q1: **checked** — searched full Mathlib for `Adjunction.whiskerRight` with `IsQuillen`,
  right-Quillen postcomposition, `adj.isRightQuillen`, and the two preservation fields. No target
  theorem exists; the canonical whiskering adjunction and base projection are used.
- Q2: **checked** — searched all TauCeti source, including the injective dual. No replacement or
  duplicate was found. The two goals and the `hG` intermediate term were included in the searches.
- Q3: **declined** — retained `SmallCategory D`, categories and model structures on `M` and `M'`,
  `IsAccessibleModel.{w}` on both bases, and `[adj.IsQuillen]`. The accessibility premises form the
  named target/source diagram structures and the last is the substantive Quillen premise; no
  checked counterexample was supplied. There is no extra accessibility hypothesis on `M'`.
- Q4: **checked** — `D`, `M`, `M'`, `F`, `G`, and `adj` all occur in the conclusion. The Kan-only
  universe `w'` does not occur; `hG` is proof-local rather than a leaked section variable.
- Q5: **checked** — declaration span 28; maximum source line 100 characters.

### `isQuillen_whiskerRight_accessibleInjectiveModelCategory`

- Q1: **checked** — searched full Mathlib for the same whiskering expression with
  `IsQuillen`, its left-Quillen dual, `Adjunction.IsQuillen.isLeftQuillen`, and both preservation
  fields. No replacement exists; all are reused directly.
- Q2: **checked** — searched all TauCeti source and the projective parallel. No duplicate was
  found. The two goals and the `hF` intermediate term were included in the searches.
- Q3: **declined** — retained smallness of `D`, both base categories/model structures, both
  accessibility instances at the diagram level, and `[adj.IsQuillen]`, for the reasons recorded on
  the projective declaration; no checked counterexample was supplied.
- Q4: **checked** — all section variables are used, the Kan-only universe is absent, and `hF` is
  proof-local.
- Q5: **checked** — declaration span 30; maximum source line 100 characters.

### Mechanical and consumer evidence

- `build-round1-final.log`: changed-module `--wfail` build passes.
- `source-replay-round1.log`: changed source passes `-DwarningAsError=true`.
- `consumer-round1-final.log`: all four results are exercised on `Type w`; the nonidentity Boolean
  negation functor, empty-source right Kan case, identity base adjunction, and mixed index
  universes all elaborate.
- `public-api.log`: four signature reports and four axiom reports; only `propext`,
  `Classical.choice`, and `Quot.sound` occur.
- `scoped-lint-round1.log`: one changed module, 58 declarations, 13 environment linters, no
  finding.
- `native-axioms-round1.log`: 58 compiled declarations, zero violations.
- `module-system-round1.log`: the changed module opts into the module system.
- `long-lines-round1.log`, `character-lines-round1.log`, and `diff-check-round1.log`: pass.

The manual documentation review nevertheless found the missing Kan-existence prose described in
`SELF-REVIEW.md`; that issue is repaired for the next complete round.

## Round 2 — candidate `1d7cd117db2f7731a20c5413e55cf60f9ee78f0a`

All five checks were rerun for every declaration after the documentation edit. The new actual
search results are in `reuse-round2.log`; `declaration-spans-round2.log` has the new spans.

### `isQuillen_lanAdjunction_accessibleProjectiveModelCategory`

- Q1: **checked** — repeated full-Mathlib searches for the `lanAdjunction`/`IsQuillen`
  statement expression and the right-Quillen/projective proof goals. No replacement was found;
  the existing terms remain the canonical ones.
- Q2: **checked** — repeated full-TauCeti searches, including the dual form and private
  declarations. No duplicate was found; all proof goals use the existing class equations and
  component lemmas.
- Q3: **declined** — reinspected both small-category instances, base category and model structure,
  both accessibility instances, and left Kan existence. They are exactly the hypotheses needed to
  form the displayed structures and adjunction; no checked counterexample was supplied and no new
  preservation condition was added.
- Q4: **checked** — rechecked that `w` and `w'` are independent, that the accessibility instances
  occur at those respective levels, and that no postcomposition-only variable leaks into the
  declaration.
- Q5: **checked** — declaration span 29 (at most 50); maximum source line 100 characters.

### `isQuillen_ranAdjunction_accessibleInjectiveModelCategory`

- Q1: **checked** — repeated full-Mathlib searches for `ranAdjunction`/`IsQuillen` and the
  left-Quillen/injective proof goals. No replacement was found.
- Q2: **checked** — repeated full-TauCeti searches, including the left-Kan dual and private
  declarations. No duplicate or parallel helper was found.
- Q3: **declined** — reinspected both small-category instances, base category/model structure,
  both accessibility instances, and right Kan existence. These form the named structures and
  `f.ranAdjunction M`; no checked counterexample was supplied.
- Q4: **checked** — rechecked every section variable and the independent index levels; no
  postcomposition-only universe occurs.
- Q5: **checked** — declaration span 36; maximum source line 100 characters.

### `isQuillen_whiskerRight_accessibleProjectiveModelCategory`

- Q1: **checked** — repeated full-Mathlib searches for `whiskerRight`/`IsQuillen`,
  `adj.isRightQuillen`, and the fibration/trivial-fibration goals. No replacement was found;
  `Adjunction.whiskerRight` and the existing preservation projection are used.
- Q2: **checked** — repeated full-TauCeti searches, including the injective dual and `hG`. No
  duplicate was found.
- Q3: **declined** — reinspected smallness of `D`, both base categories/model structures, both
  accessibility instances at the diagram level, and `[adj.IsQuillen]`. These are required by the
  displayed constructions and conclusion; no checked counterexample was supplied. Accessibility
  on `M'` is only the target construction's own hypothesis.
- Q4: **checked** — rechecked all of `D`, `M`, `M'`, `F`, `G`, and `adj` in the conclusion; `hG`
  stays proof-local and the Kan-only `w'` is absent.
- Q5: **checked** — declaration span 29; maximum source line 100 characters.

### `isQuillen_whiskerRight_accessibleInjectiveModelCategory`

- Q1: **checked** — repeated full-Mathlib searches for `whiskerRight`/`IsQuillen`, the
  left-Quillen dual, `Adjunction.IsQuillen.isLeftQuillen`, and the cofibration goals. No
  replacement was found.
- Q2: **checked** — repeated full-TauCeti searches, including the projective parallel and `hF`.
  No duplicate was found.
- Q3: **declined** — reinspected smallness of `D`, both base categories/model structures, both
  accessibility instances, and `[adj.IsQuillen]`; no checked counterexample was supplied. No extra
  accessibility or preservation premise was introduced.
- Q4: **checked** — rechecked every section variable; `hF` is proof-local and the Kan-only
  universe is absent.
- Q5: **checked** — declaration span 30; maximum source line 100 characters.

### Round 2 evidence

`build-round2.log`, `source-replay-round2.log`, `consumer-round2.log`,
`public-api-round2.log`, `scoped-lint-round2.log`, `native-axioms-round2.log`,
`module-system-round2.log`, `long-lines-round2.log`, `character-lines-round2.log`, and
`diff-check-round2.log` all pass. The public axiom lists still contain only the three permitted
axioms. The ordinary consumer still exercises all four results and the mixed-universe signatures.
The second full criterion pass found no unresolved defect.
