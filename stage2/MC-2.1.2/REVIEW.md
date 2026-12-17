# Direction A review: identity, composition and opposites

## Scope proved

This is a complete proof of **Direction A only**, not of all ModelCategories §2.1.2.
It adds no Over/Under or special pushout/composition result and no derived-adjunction result.

`QuillenClosure.lean` publicly defines:

- `CategoryTheory.Adjunction.isQuillen_id`: `(Adjunction.id : 𝟭 C ⊣ 𝟭 C).IsQuillen`;
- `CategoryTheory.Adjunction.IsQuillen.comp`: from `h₁ : adj₁.IsQuillen` and
  `h₂ : adj₂.IsQuillen`, a proof of `(adj₁.comp adj₂ : F ⋙ H ⊣ I ⋙ G).IsQuillen`;
- `CategoryTheory.Adjunction.IsQuillen.op`: from `h : adj.IsQuillen`, a proof of
  `(adj.op : G.op ⊣ F.op).IsQuillen`.

The class used is exclusively the existing `CategoryTheory.Adjunction.IsQuillen` from
`TauCeti/AlgebraicTopology/ModelCategory/Quillen.lean`. There is no second Quillen predicate,
new global projection instance, composite adjunction reimplementation or existence-only wrapper.

## Source and binder comparison

The roadmap source is
`TauCetiRoadmap/ModelCategoryTheory/ModelCategories/README.md`, §2.1.2. Its first sentence asks
for identities, composites and the opposite, with Mathlib's model structure on `Cᵒᵖ`.

- Identity is stated for precisely Mathlib's `CategoryTheory.Adjunction.id`, with both functors
  `𝟭 C`, not for an arbitrary endoadjunction.
- Composition uses precisely Mathlib's `adj₁.comp adj₂`. Its explicit type records the expected
  left functor `F ⋙ H` and right functor `I ⋙ G`. The three object and hom universes are
  independent. The two premises concern exactly the two input adjunction terms.
- Opposite uses precisely Mathlib's `adj.op` from `Adjunction/Opposites.lean`. The explicit type
  records the left-to-right reversal: `G.op ⊣ F.op`. No `leftOp`/`rightOp` transport is used.
- The only mathematical premises are the model structures needed by the existing `IsQuillen`
  class and the named input Quillen proofs. There is no fibrancy, cofibrancy, smallness,
  accessibility or additional adjunction hypothesis.

For composition, preservation is chained first through `F`, then `H`, for cofibrations and
separately for trivial cofibrations. For opposites, `adj.isQuillen_iff_isRightQuillen` first gives
right-Quillen preservation by `G`. The canonical opposite classes make the two required fields
for `G.op` definitionally the preservation of fibrations and trivial fibrations by `G`; this is
noted at the exact proof site. No fragile equality transport occurs.

## Verification performed

From the main checkout, with `LEAN_PATH` unset:

```text
python3 .skill/tauceti-contribute/scripts/tauceti.py lake env lean \
  .ultramath/smxrpdmaf/m1/QuillenClosure.lean
```

Result: exit 0, no output/warnings. The same command with `lean --version` reports Lean 4.37.0.
No system Lean was used, and Lake builds were not run.

The verification-only copy `.scratch/Audit.lean` adds axiom and signature probes. All three
declarations depend on exactly `[propext, Classical.choice, Quot.sound]`. Read-back signatures
have only the intended binders; in particular no unused section model-category instance appears.
The source file has no `sorry`, new axiom, `native_decide`, `set_option`, `unsafe`, explicit
meta declaration or `import all`. Every proof is at most eight lines, all lines are at most 100
characters, and the source/token and whitespace checks passed.

The existing Quillen source predates its olean by about five seconds, consistent with the pinned
artifact being built from that source. Mathlib Opposite's pinned olean was also present. Fresh
integration validation remains explicitly deferred below rather than being claimed here.

## Non-vacuity

`.scratch/ConcreteChecks.lean` is a verification-only copy of the final proof file plus an example
on `Discrete (PUnit.{1})`. It installs the model structure whose cofibrations, fibrations and weak
equivalences are all isomorphisms, using Mathlib's limits/colimits on the terminal category. It
then elaborates `isQuillen_id`, `h.comp h`, and `h.op`. Pinned elaboration succeeds with no
warnings. This is a concrete downstream witness of all three public lemmas; the example and its
extra import are deliberately not part of the library proof file.

The roadmap's set-based Checks were inspected but not separately formalized. They are not needed
as assumptions in this development.

## Quality pass Q1–Q5

- **Q1 Mathlib duplicates: checked.** Mathematical-content and exact-name searches over pinned
  Mathlib found no `IsQuillen`, `IsLeftQuillen`, `IsRightQuillen`, identity/composite/opposite
  Quillen declaration. The proofs reuse Mathlib `Adjunction.id`, `Adjunction.comp`,
  `Adjunction.op`, the opposite model structure and the existing Tau Ceti central equivalences.
- **Q2 Tau Ceti duplicates, on main and open PRs: checked.** Current `programme` has only the MC
  §2.1.1 definitions and identity example. Scoped history contains the §2.1.1 commit and no
  closure declarations. Current upstream main has no Quillen file. GitHub open-PR searches for
  `IsQuillen` and `isQuillen_id` returned zero results. A broader `Quillen` search returned only
  unrelated generalized-cohomology/other roadmap uses, and the `ModelCategories` search found
  only the separate recognition PR #61541. No block was copied from another file.
- **Q3 Hypotheses: checked.** Category and model-category binders are needed to state the existing
  adjunction and `IsQuillen` types. For composition, dropping `h₂` fails by taking `h₁` to be the
  identity on the trivial model structure on sets and `adj₂` the roadmap's non-left-Quillen
  identity from that structure to the injective–surjective structure; dropping `h₁` is symmetric
  with the second factor the identity. The fold map from a two-point set to a point is the
  roadmap's explicit failed cofibration. For opposites, dropping `h` is also false: for that same
  adjunction, the opposite trivial-cofibration condition would send every surjection to a
  bijection, and the same fold map is a counterexample. Identity has no Quillen premise.
- **Q4 Section variables: checked.** `#check @...` confirmed all and only the required binders.
  The identity declaration's local `C` does not inherit the unrelated section variables `D` or
  `E`; composition uses all three model categories; opposites use only the original two.
- **Q5 Proofs of at most 50 lines: checked.** Identity/composite/opposite proof bodies contain
  5/8/8 lines respectively. No private helper duplicates an existing result.

## Coordinator-only remaining steps

1. Integrate Direction A with Direction B in the chosen target file and run a fresh pinned
   integration/module build and repository linters. Only isolated pinned elaboration was done here.
2. Independently interpret the integrated statements against MC §2.1.2, including the slice forms
   outside this direction.
3. Commit one MC §2.1.2 topic if appropriate; no branch, pin, main checkout, PR, issue or comment
   was changed by this member.
