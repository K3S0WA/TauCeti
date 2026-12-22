# AccessibleLimits §1.2.5 preflight — accessible joint equifier

Canonical `ModelCategoryTheory/AccessibleLimits/README.md:151–153`, at roadmap commit
`d6212b789d0151cde47b878ba843ca5c26e63bb1`, says to prove the same result as §1.2.4 for the joint
equifier of fewer than κ pairs. Thus, for `ι` with `HasCardinalLT ι κ`, families
`F G : ι → K ⥤ L`, and `φ ψ : ∀ i, F i ⟶ G i`, under the componentwise standing `(κ, λ)`
hypotheses with only each `F i` preserving κ-presentable objects, prove all three:

1. `(jointEquifier φ ψ).FullSubcategory` is κ-accessible;
2. `IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ` for every object of it;
3. `(jointEquifier φ ψ).ι` preserves κ-filtered colimits and `lam.ord.ToType`-chain colimits.

The target must retain the family-level smallness `HasCardinalLT ι κ` and must not strengthen it to
finite `ι`, assume any `G i` preserves presentables, or prove only a single-equifier special case.
The `jointEquifier_unit` and `jointEquifier_self` checks provide non-vacuity cases but do not replace
the arbitrary-family theorem.

The canonical reduction packs the family into `Functor.pi' F : K ⥤ (∀ i, L)` and the natural
transformations with `NatTrans.pi'`. Local §1.1.3 supplies `isCardinalAccessibleCategory_pi`,
`isCardinalPresentable_pi_iff`, and `isCardinalPresentable_pi_of_forall` for the κ-small product.
Selected §1.2.4 A supplies ordinary-equifier accessibility, ambient-detected presentability, and
inclusion preservation. The joint property must be identified with the ordinary equifier of the
packed transformations, with componentwise proofs of accessibility and chain preservation for the
packed functors.

Current upstream is `a89e8dee919c3d813e559c1cd243b57ec80cfd5d`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Both branches start from programme integration
`6da77fdf97384897616e6454a0b798707bab1f26`, which contains selected §1.2.4 A at
`3622f4bbb6561370f8ccb8f4366abc280de45c7e`. Its source is byte-identical to the independently
checked candidate. No new integrated-tree build is claimed.

Fresh GitHub searches under `api/` returned zero open PRs for `equifier`, `equifier accessible`,
`joint equifier`, and `jointEquifier`. Only own #7256 matched the Intention searches. No external
action was taken.

Allocated with shared rc2 packages and no full-cache setup:

- Direction A: `pr/joint-equifier-accessible`, `../verify-joint-equifier-accessible`: pack with
  `Functor.pi'`/`NatTrans.pi'`, discharge the product hypotheses via §1.1.3, and apply ordinary
  §1.2.4 directly;
- Direction B: `al/joint-equifier-accessible`, `../verify-joint-equifier-accessible-alt`: use the
  packed functor only to obtain joint presentable factorization, then directly construct the joint
  `cardinalInd` or final restricted dense generator instead of invoking §1.2.4's accessibility
  theorem.

Both must compile the changed module and an ordinary-import consumer covering accessibility, both
presentability directions, both inclusion-preservation conclusions, and a non-vacuity family. No
full verifier is authorized in the run. Disk after allocation is 65 GiB free; the 15/10 GiB
small-build start/floor rules apply.

Launched `smxz6vhly` with two `moonshotai/kimi-k3.1-pro` members at maximum reasoning effort,
400 model steps per member and a 720-minute deadline. No candidate, coordinator replay, accepted
solution, full receipt, or external result exists at launch.
