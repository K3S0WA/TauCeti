# Direction B: Smith recognition review

## Result

`Smith.lean` is a standalone, sorry-free replacement for the recovery draft. It contains the
complete construction, not a conditional helper. The central declaration is
`HomotopicalAlgebra.exists_modelCategory_of_smith`, with exactly this signature (the namespace is
the repository's normal model-category namespace):

```lean
theorem exists_modelCategory_of_smith [IsLocallyPresentable.{w} C] (W I : MorphismProperty C)
    [I.IsSmall.{w}] [W.HasTwoOutOfThreeProperty] [W.IsStableUnderRetracts] (hI : I.rlp ≤ W)
    [(I.rlp.llp ⊓ W).IsStableUnderCobaseChange]
    [(I.rlp.llp ⊓ W).IsStableUnderTransfiniteComposition.{w}]
    (hW : SolutionSetConditionAt.{w} W I) :
    ∃ M : ModelCategory C,
      @weakEquivalences _ _ M.categoryWithWeakEquivalences = W ∧
        @cofibrations _ _ M.categoryWithCofibrations = I.rlp.llp ∧
        ∃ J : MorphismProperty C, J.IsSmall.{w} ∧ J.rlp.llp = I.rlp.llp ⊓ W
```

No coproduct-stability or accessibility premise occurs. In particular, there is no global
`IsStableUnderCoproducts` instance argument. Coproduct stability is constructed locally by
`isStableUnderCoproducts_of_isStableUnderTransfiniteComposition`.

The named `@[instance_reducible] noncomputable def smithModelCategory` selects the model structure
from the current recognition theorem for a supplied small dense `J`. Its characteristic API is:

- `weakEquivalences_smithModelCategory`: the weak equivalences are `W`;
- `cofibrations_smithModelCategory`: the cofibrations are `I.rlp.llp`;
- `fibrations_smithModelCategory`: the fibrations are exactly `(I.rlp.llp ⊓ W).rlp`;
- `trivialCofibrations_smithModelCategory`: the trivial cofibrations are `I.rlp.llp ⊓ W`;
- `trivialFibrations_smithModelCategory`: the trivial fibrations are `I.rlp`.

The fibration proof is the required calculation `J.rlp = J.rlp.llp.rlp = (I.rlp.llp ⊓ W).rlp`,
using `rlp_llp_rlp` and the proved small-`J` equality.

## Statement and source comparison

- `ModelCategoryTheory/ModelCategories/Suggested.lean`, section `Smith`: the central signature was
  compared binder by binder. Its order, universe bounds, instance binders, explicit `hI`/`hW`, and
  three-part existential conclusion are unchanged. The roadmap defines the same solution-set
  condition already present on main; that definition was not altered.
- Beke Theorem 1.7 (`.scratch/Beke.txt`, lines 368–387) was read and used: c0–c3 map to the exact
  central hypotheses and the prescribed classes map to the named class lemmas.
- Beke Lemma 1.8 (lines 388–490) was read. `IsDenseBetween J I W` is precisely its per-square
  condition: for every `sq : Arrow.mk i ⟶ Arrow.mk w`, it returns `j : J` and arrow morphisms
  `a`, `b` with `a ≫ b = sq`. The containment `J ≤ I.rlp.llp ⊓ W` is deliberately a separate
  hypothesis, as in the source. Density yields `W ⊓ J.rlp ≤ I.rlp`; the second retract argument
  and saturation give `J.rlp.llp = I.rlp.llp ⊓ W`. This avoids the modified cell(J) construction
  but proves the same generating-class equality.
- Beke Lemma 1.9 (lines 490–532) was read and used. The retained construction pushes out along a
  solution-set square, factors the corner map by the ordinary small object argument, and proves the
  resulting interpolant lies in `I.rlp.llp ⊓ W` using `hI` and postcomposition two-out-of-three.
- HTT Proposition A.2.6.10 (`.scratch/HTT.txt`, around lines 46350–46410) was consulted for
  comparison only. It assumes accessibility of `W`; that stronger route is not used or assumed.

## Precise changes from the recovery draft

1. Deleted the entire obsolete `CoproductSaturation` section and its partial-coproduct chain.
   Imported main's proved coproduct-saturation module instead.
2. Removed the extra coproduct-stability argument from the model-structure assembly.
3. Replaced `import all SolutionSetCondition` by public calls to `exists_solutionSet`; the example
   also exercises `SolutionSetConditionAt.of`. No definition unfolding is needed downstream.
4. Updated recognition calls to current main: `exists_modelCategory_of_generators` receives `hI`
   directly, not the old constructed `I.rlp ≤ W ⊓ J.rlp`. The second retract helper receives only
   `J.rlp.llp ≤ W`, obtained from saturation.
5. Replaced public existence-only `exists_smithModelData` by the named model structure, all five
   class lemmas, and the short exact central corollary.
6. Added `llp_rlp_eq_inf_of_isDenseBetween`; it does not need smallness of `I` or `hI`.
7. Added public `IsDenseBetween.of` and `IsDenseBetween.exists_factorization` and used the latter in
   the lifting proof. Added the two-object discrete density witness.
8. Updated the module documentation, removing the stale obstruction claim and citing both Beke
   lemmas.
9. Removed the now-unused `SmallObject.WeakFactorizationSystem` import after a successful test
   without it. Added `Mathlib.CategoryTheory.Presentable.Type` for the compiled set example.
10. Added a concrete `Type u` Smith application with `W = ⊤` and `I = {∅ ⟶ ∗}`.

The proofs of the original density construction are otherwise retained. No old `eqToHom` partial
coproduct implementation is present.

## Verification evidence

- Toolchain: Lean 4.37.0 (commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`), invoked from main
  through `.skill/tauceti-contribute/scripts/tauceti.py lake env ... lean`.
- `elaboration.log`: final standalone module elaboration and production of the isolated Smith
  module artifact succeeded, exit 0, with no Lean diagnostics.
- `Downstream.lean` and `axioms.log`: ordinary downstream import, public API use, fully printed
  signatures, and axiom checks succeeded, exit 0. Every declaration checked there has only a subset
  of `propext`, `Classical.choice`, and `Quot.sound`.
- `axioms.log` confirms the exact central quantifiers and all named construction parameters. There
  is no hidden accessibility, coproduct, or strengthened solution-set binder.
- Final source scan: no `sorry`, new axiom, `native_decide`, `set_option`, `import all`, unsafe or
  meta declaration. The sole `change` expands the standard definition of trivial fibrations and has
  an adjacent explanation. There is no `erw`, `HEq`, or `eqToHom` repair.
- All source lines are at most 100 characters. All declaration spans are below 50 lines.
- No full Lake build, PR-shaped verifier, merge, push, branch edit, or main-checkout modification
  was performed, as required.

### Source/artifact alignment

Main's `Recognition.lean` source is newer than its pre-existing `.olean`: the source was timestamped
14:06:57 and the stale artifact 08:49:38. Without correction, the artifact still demanded the old
`I.rlp ≤ W ⊓ J.rlp`. I elaborated the existing current `Recognition.lean` once into an isolated
`.verify` tree under this member directory, mirrored the other existing artifacts there by
read-only symlinks, and prepended that tree only for verification. The coproduct artifact was
already current (14:10:51). Neither source nor main Lake output was changed. The final proof uses
the current source API, not a compatibility workaround for the stale artifact. An ordinary fresh
build still needs to be run later by the coordinator; it was forbidden here.

## Quality pass and area review

- Q1 Mathlib duplicates: **checked** — searched current pinned Mathlib by declaration names and
  mathematical content for Smith recognition, density between morphism properties, small dense
  generators, lifting-closure saturation, and all new declaration names. No direct replacement was
  found. Existing recognition, retract-argument, lifting, saturation, small-object, and presentable
  Type results are used rather than reimplemented.
- Q2 Tau Ceti duplicates, on main and in open PRs: **checked** — searched main by the same names,
  the central formula `J.rlp.llp = I.rlp.llp ⊓ W`, and the density proof shape; no Smith module or
  competing declaration was present. Public web searches for the exact central name,
  `smithModelCategory`, `IsDenseBetween`, and Smith recognition pull requests returned zero
  matches. The web index is not treated as an exhaustive live-PR API audit.
- Q3 Hypotheses: **declined** — no assertion of a complete minimality/counterexample suite is made.
  The central binders are retained exactly as mandated; removal was not attempted. The coproduct
  premise was derived, and unnecessary `I.IsSmall`, `hI`, and W retract stability were not added to
  helpers where their statements do not need them. Detailed dispositions follow below.
- Q4 Section variables: **checked** — inspected every printed declaration, including `include hI
  hJ hd` on the named construction. No unused section-variable warnings occurred in the final
  elaboration.
- Q5 Proofs of at most 50 lines: **checked** — the longest declaration span is the 40-line central
  declaration (most of it statement); all proofs and the construction definitions are shorter.

### Hypothesis dispositions

- `IsDenseBetween.of` / `.exists_factorization`: the category, property variables, square data and
  density proof are needed to state the corresponding introduction/elimination forms; no closure
  assumptions were added.
- `inf_rlp_le_rlp_of_isDenseBetween`: density is kept. As a counterexample without it, on sets take
  `W = ⊤`, `J = ⊥`, and `I = {∅ ⟶ ∗}`. Then `W ⊓ J.rlp = ⊤`, while `∅ ⟶ ∗` is not in `I.rlp`
  (a lift from the point to the empty type would be required). No other typeclass hypotheses occur.
- `exists_isSmall_isDenseBetween`: local presentability, small `I`, two-out-of-three, `hI`, and the
  exact `SolutionSetConditionAt` are `declined`; this is Beke Lemma 1.9's stated input. W retract
  stability is not assumed because the statement and proof do not require it.
- `llp_rlp_le_of_le_of_isStable`: the small-object argument and the four stated closure laws are
  `declined`; this helper is exactly the saturation comparison and was not advertised under weaker
  closure assumptions.
- `llp_rlp_eq_inf_of_isDenseBetween`: `HasCoproducts`, the small-object argument for `J`,
  two-out-of-three and retract stability of `W`, the two closure laws of `I.rlp.llp ⊓ W`, `hJ`, and
  density are `declined`. In contrast to the old packaged helper, small `I` and `hI` are absent.
- `smithModelCategory` and its five class lemmas: all local-presentability, smallness, W and
  saturation assumptions, `hI`, `hJ`, and density are `declined`. These are the explicit inputs of
  the named intermediate construction, not additions to the central theorem.
- `exists_modelCategory_of_smith`: every listed premise is `declined` for removal because the task
  fixes this exact roadmap signature. No minimality conclusion is inferred from the proof or from
  properties of the model structure in the conclusion.

## Non-vacuity and roadmap Checks

- **Formalized:** the discrete two-object density witness, and a full application of
  `exists_modelCategory_of_smith` on `Type u` with all maps weak and the singleton generating map
  `∅ ⟶ ∗`. In the latter, every solution set is the singleton `{i}` belonging to `I` (and hence to
  `W = ⊤`); the two squares are `𝟙 _` and the original square. The lifting-class closure instances
  are standard, and local presentability of `Type u` is supplied by Mathlib. This compiles all
  Smith hypotheses and gives a model category whose weak equivalences are `⊤`.
- **Only mathematically discussed, not fully formalized:** the alternative Check with bijections
  and the two-map trivial-structure generating set. Also, the file does not separately compute the
  lifting classes `I.rlp.llp` and `(I.rlp.llp ⊓ ⊤).rlp` on sets as injections and surjections. The
  compiled example discharges non-vacuity and instantiates the second Check, but those explicit
  set-map identifications remain separate computations and are not claimed as formalized.

## Remaining limitations

There is no mathematical `sorry` or conditional gap in Smith.lean. The remaining checks are the
coordinator's fresh integrated build and the explicit set-example class computations just named.
The stale pre-existing recognition artifact explains why verification used an aligned isolated
source overlay rather than main's old `.olean`.
