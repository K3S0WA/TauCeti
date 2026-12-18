# WFS §3.2.1 — definition/API candidate (m1)

## Outcome and files

**Complete focused candidate; canonical installation and full PR verification deferred to the
coordinator.** The final source is the mirrored canonical location

- `TauCeti/CategoryTheory/MorphismProperty/Accessible.lean`
  (170 lines, 6840 bytes, SHA-256
  `9e2cc7126888c3c4ed869d82ce9550d8bf404f60f4a62ed092639d158febc935`).
- `Checks.lean` is an independent downstream consumer with exactly one ordinary import:
  `import TauCeti.CategoryTheory.MorphismProperty.Accessible`.

Successful final logs are `logs/candidate-focused-final.log` (diagnostic-free exit 0),
`logs/checks-final.log` (statement, API and axiom output; exit 0), `logs/style-final.log`,
`logs/environment-final.log`, and `logs/artifacts-final.sha256`. `Probe.lean` and
`probe-01.log` record the earlier successful minimal probe; the probe is not imported by the final
candidate. No root Tau Ceti file, pin, cache configuration, dependency or tool was edited.

Final fixture: project HEAD `114a52225e2a9e277d3aa97110e3f10218fa42d9`, recorded
upstream `tauceti/main` `3777c6a468d492b6097421881649945511866ae7`, Lean 4.37.0,
Mathlib `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. Work began at project HEAD
`147beec2a2e320d4628d6dc6eeb1fe18763b9c3d`; the intervening coordinator commit changed only
progress/cache records. The mathematical dependencies used here are unchanged, and the final
build was run after the HEAD update. Final `df -h` reports 47 GiB available, above the 20 GiB
requirement.

## Exact definition and public API

In `CategoryTheory.MorphismProperty`, for `{C : Type u} [Category.{v} C]`, the definition is
literally

```lean
@[expose]
def IsAccessibleWFS (L R : MorphismProperty C) : Prop :=
  IsLocallyPresentable.{w} C ∧ IsWeakFactorizationSystem L R ∧
    ∃ h : FunctorialFactorizationData L R, h.Z.IsAccessible.{w}
```

The exported `#print` in `logs/checks-final.log` confirms universes `{w, v, u}`, implicit `C` and
category instance, explicit `L R`, and `Functor.IsAccessible` of the actual `h.Z`. A downstream
`rfl` equality checks the complete proposition against the roadmap conjunction, not merely an
`#check` of its result type.

The namespace `IsAccessibleWFS` exposes:

| Declaration | Consumable result |
| --- | --- |
| `mk` | Introduction from local presentability, WFS, and the original accessible-factorization existential. |
| `of` | Introduction from an explicit `F` and a proof of `F.Z.IsAccessible`. |
| `isLocallyPresentable` | First conjunct. |
| `isWeakFactorizationSystem` | Second conjunct. |
| `exists_functorialFactorizationData` | Original third-conjunct existential elimination. |
| `functorialFactorizationData` | A named, chosen, intrinsic `FunctorialFactorizationData L R` witness. |
| `functorialFactorizationData_Z_isAccessible` | Accessibility of precisely that chosen witness's `Z`. |
| `factorizationData` | Ordinary `FactorizationData L R`, obtained using Mathlib's existing projection. |

Thus the existence content is usable as data, not just hidden in an existential corollary.
`Checks.lean` consumes the chosen witness's accessibility and the ordinary factorization's `.fac`,
`.hi`, and `.hp` fields from the separate import.

## Q1 — duplicate/content check

- Exact searches for `IsAccessibleWFS` and `isAccessibleWFS` found no declaration in the current
  canonical Tau Ceti tree, current HEAD, recorded `tauceti/main`, or the separately recorded
  `omm/main`. The proposed `Accessible.lean` path is absent at those refs. No upstream ref or pin
  was moved during this check. Read-only GitHub Search Issues API queries for open
  `IsAccessibleWFS` and `isAccessibleWFS_of_isSmall` issues/PRs both returned `total_count: 0`
  with `incomplete_results: false`; exact URLs and responses are in
  `logs/upstream-open-search.log`.
- Recorded upstream `3777c6a…` predates the local
  `TauCeti/CategoryTheory/MorphismProperty/Factorization.lean`; the working checkout is therefore
  the authoritative base for the requested integration with §3.1.x. Its `lFun`, `rFun`, `copoint`,
  `point`, realization results and small-object code were left untouched.
- `TauCeti/CategoryTheory/SmallObject/AccessibleFactorization.lean` already proves
  `llp_rlpFactorizationData_Z_isAccessible` and an existential accessible-factorization result for
  small generating families. That is later §3.2.2 input, not the pair-of-classes definition in
  §3.2.1. This candidate does not duplicate or substitute `isAccessibleWFS_of_isSmall`.
- Mathlib supplies the reused definitions `FunctorialFactorizationData` (including its actual `Z`
  and ordinary `factorizationData`), `IsWeakFactorizationSystem`, `IsLocallyPresentable`,
  `Functor.IsAccessible`, and `Arrow.leftFunc`. No parallel replacement was introduced.

## Q2 — roadmap/GKR fidelity and hidden binders

Roadmap §3.2.1, exact `Suggested.lean`, and GKR Definition 2.4 (paper pp. 5–6) agree on three
components: a locally presentable ambient category, a WFS, and one functorial realization whose
middle-object functor is accessible. The candidate matches them conjunction-by-conjunction.

There is no extra regular-cardinal parameter, small generating family, chosen global factorization
structure, monad/coalgebra coherence, accessibility of `lFun`/`rFun`, or universal accessibility
quantifier. GKR's `E : M² ⥤ M` is represented by `h.Z : Arrow C ⥤ C`. The universe `w` scopes both
local presentability and functor accessibility exactly as in `Suggested.lean`.

## Q3 — hypothesis and side-condition audit

Each proposed strengthening is **declined** for the structural reason below, rather than supported
by a fabricated counterexample:

| Possible extra premise/strengthening | Disposition |
| --- | --- |
| Regular cardinal `κ` or `[Fact κ.IsRegular]` | Declined: the target uses unbundled `IsAccessible`; any cardinal remains internal to Mathlib's definition. |
| `I.IsSmall`, a generating class, or small-object premises | Declined: these belong to the later sufficient theorem §3.2.2, not this property. |
| Typeclass premises `[IsLocallyPresentable C]` or `[IsWeakFactorizationSystem L R]` on the definition | Declined: both are explicit conjuncts of the property itself. Constructors take exactly their components. |
| A supplied `F` as a parameter to the definition | Declined: this would change a property of `(L,R)` into factorization-dependent structure. `of` merely introduces the required existential. |
| Accessibility for every factorization | Declined: the source has the existential quantifier, which is retained verbatim. |
| `lFun`, `rFun`, identity-on-arrow, or another endofunctor accessible | Declined: both the existential and named-witness projection are typed with `F.Z`. |
| Monad/coalgebra/algebraic-WFS coherence | Declined: later roadmap layers, absent from GKR 2.4. |
| Separate accessibility of `Arrow C` or a new preservation theorem | Declined: unnecessary for the example; the existing `Arrow.leftFunc` instance only needs accessibility of `C`, inherited from local presentability. |

For the general example, `[IsLocallyPresentable.{w} C]` is not hidden: it is the explicit theorem
premise needed to prove the first conjunct and to obtain Mathlib's source-projection accessibility
instance. The WFS and factorization proofs have only the fixed `[Category C]` structural premise.
No global instance declaration was attempted or needed; local `let _ : IsIso ...` bindings simply
consume class-valued morphism-property hypotheses.

## Q4 — genuine non-vacuity and computation

`isomorphismsTopFactorizationData` is a named actual construction:

```lean
Z := Arrow.leftFunc
i := 𝟙 _
p := Arrow.leftToRight
```

So `f = 𝟙 _ ≫ f`, the middle object is the source, and membership is `IsIso` on the left and `⊤` on
the right. `Arrow.leftFunc` is the source projection `Arrow C ⥤ C`, not an identity endofunctor on
`Arrow C`.

`isWeakFactorizationSystem_isomorphisms_top` proves exactly `(isomorphisms C, ⊤)`, not `(⊤,⊤)`:

1. `(isomorphisms C).rlp = ⊤`, since every map has the right lifting property against every iso.
2. `(⊤).llp = isomorphisms C`. For the non-obvious direction, if `f` lifts against every map, the
   diagonal of the square with top/bottom identities and both vertical maps `f` is a two-sided
   inverse (`sq.fac_left` and `sq.fac_right`). The converse is the existing iso lifting instance.
3. `HasFactorization` is supplied by the named construction, not assumed.

`isomorphismsTopFactorizationData_Z_isAccessible` changes the goal to accessibility of the actual
`Arrow.leftFunc` and closes it with the existing `Presentable.Comma` instance. No accessibility is
admitted. `isAccessibleWFS_isomorphisms_top` then uses public `IsAccessibleWFS.of`.

The candidate contains a concrete `Type 0` non-vacuity example. In addition, `Checks.lean` uses the
nonidentity map `Bool ⟶ PUnit`, `b ↦ PUnit.unit`, and proves by `rfl`:

- ordinary factorization middle object `= Bool`;
- first factor `= 𝟙 Bool`;
- second factor `= boolUnitArrow.hom`.

The composite equation and left/right memberships are checked through the ordinary public data
API. The named `Z` accessibility is also checked concretely at universe zero.

## Q5 — placement, imports, proof size and verification

The reusable candidate has the standard copyright header, `module`, `public section`, three public
mathematical imports, namespace placement beside `Factorization.lean`, and documented exposed
computational definitions. It is 170 lines with 16 named public declarations and no long proof
scripts. Both the candidate and consumer have zero lines over 100 columns. The only definitional
`change` is documented as unfolding the actual `Z` to `Arrow.leftFunc`.

The final focused command, from the project root, used the pinned tooling:

```text
python3 .skill/tauceti-contribute/scripts/tauceti.py lake env lean \
  -DwarningAsError=true -Dlinter.mathlibStandardSet=true \
  -Dlinter.unusedVariables.analyzeTactics=true \
  -Dlinter.style.longFile=1500 -Dlinter.style.longFileDefValue=1500 \
  -Dlinter.style.header=true \
  -o .ultramath/smxsrnplv/m1/TauCeti/CategoryTheory/MorphismProperty/Accessible.next.olean \
  .ultramath/smxsrnplv/m1/TauCeti/CategoryTheory/MorphismProperty/Accessible.lean
```

It exited 0 with no diagnostics (`logs/candidate-focused-final.log`). After success, all generated
`.next` artifacts were moved to their matching final artifact names. The independent consumer was
then checked by putting only the member directory first on `LEAN_PATH` and running pinned
`lake env ... lean -DwarningAsError=true Checks.lean`; it also exited 0. This demonstrates ordinary
module import, with no `import all`.

`Checks.lean` runs `#print axioms` on all 16 public declarations. Every report is exactly within
`[propext, Classical.choice, Quot.sound]`. `Classical.choice` is expected for the exposed intrinsic
existential witness and Mathlib's chosen diagonal/accessibility constructions. The final source and
consumer also pass the forbidden-construct scan recorded in `logs/style-final.log`; there are no
unverified helper declarations in the candidate and no failed mathematical proof formulations to
preserve.

### Deliberately not claimed

No full `lake build --iofail`, `lake test`, or `lake lint` was run by this member: the candidate is
outside the canonical package tree, and PR-scoped/full verification is the coordinator's job after
integrating at the mirrored path and reaching the upstream-main milestone. Consequently no cache
commands were needed or run by this member; the coordinator's separately committed logs already
record both refreshed caches and verified incremental artifacts. No unrelated rebuild was started,
no dependencies or build caches were deleted, and no CI, commit, PR, issue, cache publication or
external submission success is claimed.
