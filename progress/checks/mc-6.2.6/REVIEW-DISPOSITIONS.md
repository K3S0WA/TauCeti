# Review dispositions

## Candidate rounds

### `c91032b430c72044a11e5f9ee9a0ef7f14f5e90a`

The first candidate had a nonempty, correctly scoped `## Files` inventory. Full builds and source
replays passed. Scoped lint rejected the flipped forward hom-equivalence lemma with `simpNF`:
`flip_obj_obj` changed the hidden dependent input type. The input was first made direct and then the
global `simp` attribute was removed while retaining the named equation. A direct attempt to keep
`@[simp]` was not sufficient.

The review script also led to four changes: the local coend instance received a docstring; the two
13-line local equivalence bindings became private definitions; covariant and contravariant
parameter lists moved into shared variable sections; and dependent computation steps received
explicit explanations. Three repeated lifting blocks were replaced by the generic levelwise
lifting lemmas.

### `0cfb5a9fce96d91466ac41ee2a74402cb5d24575`

The second candidate had no long declarations, long local steps, or repeated equivalence parameter
blocks. The four remaining inline `show coend ... from f` casts were replaced by typed local maps
`f'`. This preserved the proofs and removed the last substantive silent-unfolding lead.

An additional Q3 experiment tried replacing global pullbacks by the exact evaluated pullback. It
failed to synthesize the required `PreservesLimit` instance for evaluation and was reverted without
becoming a candidate. The global instance remains in use and is marked `declined` in Q3.

### `7a2d5384fad2206cd77eb8a66eee2391487411ab`

The final candidate inventory is three files, 48 public and four private declarations in
`Tensor.lean`, four new public declarations in `QuillenBifunctor.lean`, and the main theorem plus
local coend instance in `FunctorTensor.lean`. Scoped lint and the final review script pass without
long-proof or long-step reports. No unresolved defect remains.

## Dispositions of remaining script leads

* **Re-export imports.** `EssentiallySmall` supplies the coend existence API used by the model
  theorem; `FunctorCategory.Basic` supplies evaluation and its preservation instances;
  `Preserves.Shapes.Terminal` is used by the existing initial-object instances. These are used
  re-exports, not redundant imports.
* **“structure on” without a docstring.** This is a parser false positive from the prose phrase in
  the main theorem's docstring, not a declaration.
* **Public declarations unused on the branch.** The main theorem is used by both external
  consumers. `isInitialCoend`, hom formulas, cowedge/map equations, and component equations are
  the required public interface; the external consumers exercise representative members. The
  remaining equations are parallel API for users, not private proof scaffolding.
* **Private declarations.** All four private equivalences/cores mention `coendTensor`, `coendHom`,
  or `coendFlipHom` and exist only to implement the public parametrized adjunctions. They are not
  misplaced general lemmas.
* **Possible silent unfolding.** The module-doc occurrence of “unfold” is prose. The `condition`
  proof's final `rfl` is covered by the comment immediately before its `convert` block. Typed local
  maps and comments explain the dependent coend evaluations in the cores. Other `(rfl)` bodies are
  intentional object/map computation equations with exposed definitions and adjacent comments.
* **Repeated final argument lines in `FunctorTensor.lean`.** The repeated text is only the corner
  argument list. The preceding calls prove different classes: trivial fibrations from a trivial
  fibration, fibrations from a fibration, and trivial fibrations from a trivial cofibration. The
  common lifting work is already factored.
* **Repeated trivial-fibration statements in `QuillenBifunctor.lean`.** These are required parallel
  cases with different hypotheses (`trivialFibrations` versus `trivialCofibrations`), not duplicate
  theorems.
* **Words in comments.** “target map”, “public map equations”, and similar phrases describe the
  API. They are not roadmap/status labels.

## Mechanical limitations recorded

`lake test -- --base …` completed the changed-module native axiom audit successfully, then invoked
its unscoped module-system audit and reported missing `.olean` files throughout the unbuilt library.
No full build was run. `ModuleSystemFocused.lean` checks the three actual changed artifacts and
passes. This limitation is not hidden as a successful whole-library test.
