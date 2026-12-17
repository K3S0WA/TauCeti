# AccessibleLimits §1.1.1 — verification report

## Outcome

`AccessibleLimits_1_1_1.lean` compiles and contains the complete four-clause roadmap statement as
`TauCeti.ModelCategoryTheory.AccessibleLimits.directedColimits_presentables`, together with
executable smallness and `Type 0`/`ℕ` non-vacuity checks. It has no `sorry`, new axiom,
`native_decide`, option override, unsafe/meta declaration, cast repair, or undocumented `change`.

The four constituent results and `ObjectProperty.cardinalInd` were already present in this checkout
in `TauCeti/CategoryTheory/ObjectProperty/CardinalInd.lean`, landed locally as `c8ce5e1dee` from
public PR TauCetiProject/TauCeti#59460. This file deliberately uses that API rather than duplicating
the proof. The public PR is closed with the title `[Merged by Bors]`; a GitHub open-PR search for
`cardinalInd` returned `total_count: 0`. This is not inferred acceptance from progress notes: the
compiled aggregate and axiom audit below are the verification performed here.

## Exact statement and source

See `STATEMENT.md` for the statement written before assembly and its binder-by-binder and
clause-by-clause comparison. The primary source was accessible and checked directly:
Positselski, arXiv:2310.16773, Proposition 1.2, p. 6. The PDF and text extraction are in `sources/`.
In particular, the extracted source lines 233–259 confirm that:

* closure concerns κ-directed colimits in the ambient `K`;
* the generated full subcategory itself is κ-accessible;
* presentability is measured in that subcategory and retracts are taken in `K`;
* the factorization quantifies over every map from every κ-presentable object of `K`.

No source citation was inaccessible.

## Verification command and output

Run from the unchanged main checkout on branch `programme`:

```text
python3 .skill/tauceti-contribute/scripts/tauceti.py lake env lean \
  .ultramath/smxrof9ox/m1/AccessibleLimits_1_1_1.lean
```

Final exit status: **0**. Output:

```text
'TauCeti.ModelCategoryTheory.AccessibleLimits.directedColimits_presentables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The exact output is saved in `.scratch/lean-build-final.log`. Earlier opaque-definition and
cardinal-universe errors and their states are retained in `.scratch/lean-build.log` through
`lean-build-4.log`; none is a claimed successful check. The final source also passed an explicit
scan for all forbidden constructs and the 100-character line check.

The main checkout was not edited, committed, merged, rebuilt, switched, or pushed. The scoped
PR-shaped verifier was not run because there is no committed TauCeti-only candidate diff; no module
build beyond direct elaboration of this standalone file is claimed.

## Quality pass

* **Q1 Mathlib duplicates: checked.** Inspected pinned `Presentable/Dense.lean`,
  `CardinalFilteredPresentation.lean`, `ObjectProperty/Ind.lean`, and
  `IsClosedUnderCardinalFilteredColimits.lean`. Mathlib supplies the ordinary-filtered analogue,
  dense diagrams, final functors, and filtered-generator API, but not this named four-clause
  bundle. The proof uses those results through the existing Tau Ceti `cardinalInd` API.
* **Q2 Tau Ceti duplicates, on main and in open PRs: checked.** Main already contains the exact
  four constituent results in `CardinalInd.lean`; local history identifies #59460. The GitHub API
  search `repo:TauCetiProject/TauCeti is:pr is:open cardinalInd` returned zero results. No proof or
  parallel general API is copied here.
* **Q3 Hypotheses: declined for `hS`; all others resolved.** `Category` and regularity of `κ` are
  needed to state the standard classes. The separate set-smallness instance was dropped because
  `ObjectProperty.EssentiallySmall.of_le hS` derives it; an anonymous Lean example checks this.
  Ambient accessibility is retained with a counterexample: let `K` be the category of countably
  infinite sets and all functions. Every object is the filtered union of a countable chain of
  proper countably infinite subsets, so no object is finitely presentable. With `S = ∅`, `hS` holds,
  no object lies in `S.cardinalInd ℵ₀`, but the factorization condition is vacuous, contradicting
  the fourth clause without ambient accessibility. For `hS` itself, no honest counterexample was
  constructed; it is exactly the source's `S ⊂ K_<κ` hypothesis and the presentable-generator
  argument uses it, so its Q3 status is explicitly **declined**, not asserted removable.
* **Q4 Section variables: checked.** The only section variables are `K`, its category instance,
  `κ`, and regularity, all used by the theorem and both anonymous examples. Accessibility is an
  explicit theorem hypothesis. Elaboration emitted no unused-variable warnings.
* **Q5 Proofs of at most 50 lines: checked.** The aggregate proof is four tactic lines and the
  concrete witness is five; no hidden long definitions or helper proofs were added.

## API, non-vacuity, and remaining coordinator checks

There are no new definitions in this audit file. It uses the named `cardinalInd` introduction rule
`cardinalInd_iff` and elimination/factorization rule `cardinalInd_iff_exists`; the other named
construction/class lemmas are listed in `STATEMENT.md`. The `Type 0` witness uses all
`ℵ₀`-presentable objects as `S` and the object `ℕ`, with the required regularity and accessibility
instances synthesized by Lean. The anonymous smallness example checks that `hS` yields essential
smallness, so the formulation is not vacuously relying on a missing set instance.

The coordinator should decide only whether this aggregate audit is useful as a record; the actual
mathematical implementation is already `CardinalInd.lean`. No canonical-file addition is proposed
here. Remaining external checks are repository-wide CI on whatever integration branch the
coordinator chooses and a review of the existing API against that branch; neither was run or
claimed in this isolated task.
