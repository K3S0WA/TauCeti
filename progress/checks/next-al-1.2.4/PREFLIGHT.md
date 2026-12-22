# AccessibleLimits §1.2.4 preflight — accessible equifier and presentable objects

Canonical `ModelCategoryTheory/AccessibleLimits/README.md:143–149`, at unchanged roadmap commit
`d6212b789d0151cde47b878ba843ca5c26e63bb1`, requires all three conclusions under the standing
`(κ, λ)` hypotheses with only `F` preserving κ-presentable objects:

1. `(equifier φ ψ).FullSubcategory` is κ-accessible;
2. an object `X` of that full subcategory is κ-presentable exactly when `X.obj` is κ-presentable
   in `K`;
3. the inclusion `(equifier φ ψ).ι` preserves κ-filtered colimits and colimits of
   `lam.ord.ToType`-indexed chains.

The suggested theorem covers only the first two, so the run explicitly includes the third.
There must be no `G`-presentability premise, no joint-equifier statement, and no accessibility
assumption on the equifier itself. Class-valued results should use named instances where the API
allows them; the presentability characterization must be proved in both directions.

The canonical route uses §1.1.1 with the property of being both in the equifier and κ-presentable.
Public `TauCeti/CategoryTheory/ObjectProperty/CardinalInd.lean` supplies `cardinalInd_iff_exists`,
`isCardinalAccessibleCategory_cardinalInd`, and `isCardinalPresentable_cardinalInd_iff`.
Selected local §1.2.3 B supplies the required factorization. The local §1.2.2 module supplies
repleteness and closure under colimits preserved by `F`, which is needed for the inclusion result.

Current upstream is `a89e8dee919c3d813e559c1cd243b57ec80cfd5d`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Both branches start from programme integration
`f8605b63ba568fe5c8d610551187a17817eb8a5f`, which contains upstream main and selected §1.2.3 B at
`f80c8028a67007e14edf70257a075bedb6a3a5e9`. The integrated source is byte-identical to the
independently checked candidate. Upstream changed no `CategoryTheory/Presentable` or
`CategoryTheory/SmallObject` files between `17de2ea512` and `a89e8dee91`. No new integrated-tree
build is claimed; the root's old b19 package checkout is deliberately not used for one.

Fresh GitHub searches under `api/` returned zero open PRs for `equifier`, `equifier accessible`,
`equifier presentable`, and `AccessibleLimits equifier`. Only own #7256 matched the Intention
searches. No external action was taken.

Allocated with shared rc2 packages and no full-cache setup:

- Direction A: `pr/equifier-accessible`, `../verify-equifier-accessible`: identify the equifier with
  the `cardinalInd` of its ambiently κ-presentable objects and transport §1.1.1's accessibility and
  presentability theorems, then prove inclusion preservation from §1.2.2;
- Direction B: `al/equifier-accessible`, `../verify-equifier-accessible-alt`: independently construct
  the κ-filtered generator/dense presentation directly from selected §1.2.3 and the canonical
  costructured-arrow category, avoiding a mere copy of A's `cardinalInd` transport.

Both must compile the changed module and an ordinary-import consumer that checks accessibility,
both directions of presentability, and both preservation conclusions, plus an explicit non-vacuity
case. No full verifier is authorized in the run. Disk after allocation is 68 GiB free; the 15/10
GiB small-build start/floor rules apply.

Launched `smxz502v1` with two `moonshotai/kimi-k3.1-pro` members at maximum reasoning effort,
400 model steps per member and a 720-minute deadline. No candidate, coordinator replay, accepted
solution, full receipt, or external result exists at launch.
