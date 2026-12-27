# MC §4.2.3 review — pseudo-generating Smith theorem by accessible cloven maps

## Accepted head and scope

Accepted head: `fea8042498ad7a91afb70db835f57a81832cf7fe`, branch
`mc/pseudo-generating-smith-accessible`, clean at the final gate. Prepared base:
`798ebb9af0db5b45bb584c8c438ef6dbe52c8d3a`.

Exact scope: **+578/−20 across three files**:

* `PseudoGenerating.lean`: new, 125 lines;
* `PseudoGeneratingAccessible.lean`: new, 415 lines;
* `SolutionSetCondition.lean`: +38/−20.

Source SHA-256:

* PseudoGenerating: `f2f21d455fe0652cfe0ed2ce850b72ba5566d68be628e886f78caf1a5981cb84`;
* PseudoGeneratingAccessible: `163820b0f097c433e75453a4f9005d3e1d9514f8fda0b2b6da2386703fae721a`;
* SolutionSetCondition: `11565440dad0365be3fd4086a7700db01266ee2f88303b2007b31809f550fd6f`;
* consumer: `e4e9fe603caa494e22f493abf44d7ac53691c77d18e80a0a59e73d0cf34f8883`.

## Statement and proof review

The final statement is Simpson's pseudo-generating form of Smith's theorem. For small `I` and
`K ≤ I.rlp.llp`, a map belongs to `W` when it has a square to a map of `I.rlp` whose horizontal
maps are transfinite composites of pushouts of maps of `K`. The theorem assumes two out of three
and retract stability for `W`, and pushout/transfinite-composition stability for `I.rlp.llp ⊓ W`.
It returns a model with weak equivalences exactly `W`, cofibrations `I.rlp.llp`, trivial fibrations
`I.rlp`, and a small `J` with `IsCombinatorialModel`. It does **not** assume cofibrant sources.

The proof follows the fifth note without importing `HomBound`, `HomBoundLifting`,
`NaturalPresentation`, `FilteredLifting`, `CellSubcomplex`, concatenation, continuity, flattening or
pruning. `K` and `I.rlp` are contained in `W`; `K.rlp.llp` follows by the existing small-object
saturation lemma. Cellular horizontals are then replaced by `K.rlp.llp` using two out of three.

The relaxed class is the strict image of an accessible upper-arrow functor on `Arrow (Arrow C)`.
Three categorical pullbacks add cloven structures on the top horizontal, bottom horizontal and
lower vertical maps. This avoids product functors with different source categories. Every object
gives a pseudo-generating square directly, and every such square gives a pullback object with
identity comparison isomorphisms. The general `solutionSetConditionAt_of_isAccessible_image`
therefore supplies the solution set. The original inclusion-based solution-set theorem is now a
short corollary of this general image theorem. Smith's named `smithModelCategory` supplies the
final combinatorial package.

## Exact checks run

* Warning-fatal three-module build: **3,154 jobs, PASS**.
* All three exact-source `-DwarningAsError=true` replays: **PASS**.
* Ordinary-import consumer: **8 standard-only principal axiom reports, PASS**, covering the cell
  constructor, both saturation lemmas, the general image theorem, the relaxed solution set, both
  class inclusions and the final model theorem.
* Native LocalAxioms: **81 declarations, zero violations**.
* Exact-base scoped lint: **81 declarations, 7 documentation checks, 13 environment linters,
  no findings**; scope `scoped: against 798ebb9af0db5b45bb584c8c438ef6dbe52c8d3a`.
* Actual long-lines: clean. Declaration spans: PseudoGenerating 10/max 19,
  PseudoGeneratingAccessible 29/max 40, SolutionSetCondition 15/max 26. `git diff --check` and
  forbidden-construct scans pass; final worktree is clean.
* Duplicate audit: zero exact-name hits on upstream main and pinned Mathlib. GitHub open-PR
  searches returned zero for `pseudoGeneratingWeakEquivalences` and
  `solutionSetConditionAt_of_isAccessible_image`.

The first scoped lint found two unused hypotheses on the elementary inclusion. `I.IsSmall` and
two-out-of-three were removed from that lemma only; the final roadmap theorem retains both where
they are needed. No full verifier or external CI was run. Publication attempts for this head and
for `integrated/mc-cat-model` returned `service_error: github_unavailable: the platform's git did
not finish in time`; subsequent public ref queries returned no ref, so neither is claimed as pushed.
