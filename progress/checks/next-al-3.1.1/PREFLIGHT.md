# AccessibleLimits §3.1.1 preflight — accessible categorical pullback

Canonical `ModelCategoryTheory/AccessibleLimits/README.md:226–235`, at roadmap commit
`d6212b789d0151cde47b878ba843ca5c26e63bb1`, requires under the standing `(κ, λ)` hypotheses,
with **both** `F : A ⥤ B` and `G : C ⥤ B` preserving κ-presentable objects:

1. `CategoricalPullback F G` is κ-accessible;
2. for every triple `X`, `IsCardinalPresentable X κ ↔
   IsCardinalPresentable X.fst κ ∧ IsCardinalPresentable X.snd κ`;
3. `CategoricalPullback.π₁ F G` and `π₂ F G` each preserve κ-filtered colimits,
   `lam.ord.ToType`-chain colimits, and κ-presentable objects.

The suggested conjunction covers only 1–2; the projection conclusions in the README are mandatory.
No one-sided presentability hypothesis, accessibility assumption on the pullback, or mere set-level
statement is allowed.

The canonical proof route is explicit. Form the inserter of the two functors from `A × C` to
`B × B` given by `(a,c) ↦ (F a, G c)` and `(a,c) ↦ (G c, F a)`. Its objects are quadruples
`(a,c,θ',θ'')` with maps in both directions. Use the joint equifier of the two composites with
identities to impose `θ' ≫ θ'' = 𝟙` and `θ'' ≫ θ' = 𝟙`, then construct an actual equivalence
between that joint-equifier full subcategory and `CategoricalPullback F G`. The construction must
prove the inverse equations and projection compatibilities, not merely assert that the categories
look similar. Transport accessibility, the componentwise presentability equivalence, and both
projection-colimit results through this equivalence.

Available accepted dependencies are joint equifier §1.2.5, ordinary inserter §2.1.4, and product
accessibility/presentability §1.1.3. Mathlib supplies the actual `CategoricalPullback` structure,
`Hom`, `π₁`, and `π₂`. Product hypotheses need both `F` and `G` to preserve presentables.

Current upstream is `a6aa384582d87000366d08332f0d2562829cbe9d`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Both branches start from programme integration
`00c46af382e862281f8504af40f6ee375628790a`. Fresh exact searches under `api/` returned zero open
`CategoricalPullback`/pseudopullback accessibility or presentability PRs and no matching Intention;
only own #7256 matched AccessibleLimits. No external action was taken.

Allocated with shared rc2 packages and no full-cache setup:

- Direction A: `pr/categorical-pullback-accessible`, `../verify-categorical-pullback-accessible`:
  explicit inverse-pair inserter, joint-equifier equations, equivalence, and §1.2.5 transport;
- Direction B: `al/categorical-pullback-accessible`, `../verify-categorical-pullback-accessible-alt`:
  the same required inverse-pair construction, but an independent top-level `cardinalInd`/restricted
  dense-generator packaging rather than invoking §1.2.5's accessibility theorem.

Both must compile the changed module and an ordinary-import consumer covering accessibility, both
components of presentability, both projection-colimit results, and a concrete non-vacuity triple.
No full verifier is authorized in the run. Disk after allocation is 58 GiB free; the 15/10 GiB
small-build start/floor rules apply.

Launched `smxzdoppv` with two `moonshotai/kimi-k3.1-pro` members at maximum reasoning effort,
400 model steps per member and a 720-minute deadline. No candidate, coordinator replay, accepted
solution, full receipt, or external result exists at launch.
