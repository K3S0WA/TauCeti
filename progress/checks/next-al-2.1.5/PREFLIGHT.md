# AccessibleLimits §2.1.5 preflight — accessible joint inserter

Canonical `ModelCategoryTheory/AccessibleLimits/README.md:201–204`, at roadmap commit
`d6212b789d0151cde47b878ba843ca5c26e63bb1`, says to prove the same result as §2.1.4 for the joint
inserter of fewer than κ pairs of functors. For `ι` with `HasCardinalLT ι κ` and families
`F G : ι → K ⥤ L`, under the componentwise standing `(κ, λ)` hypotheses with only each `F i`
preserving κ-presentable objects, the run therefore requires all five:

1. the joint inserter is κ-accessible;
2. an object is κ-presentable exactly when its underlying object in `K` is;
3. its projection preserves κ-filtered colimits and `lam.ord.ToType`-chain colimits;
4. its projection is conservative;
5. its projection preserves and reflects κ-presentable objects.

No finite-index or target-functor presentability assumption is allowed, and `κ = ℵ₀` is not a
special case of the standing hypotheses.

No joint-inserter declaration currently exists in TauCeti or pinned Mathlib. The canonical model is

```lean
Inserter (Functor.pi' F) (Functor.pi' G)
```

whose objects have `X : K` and a family of maps `∀ i, F i .obj X ⟶ G i .obj X`, and whose morphisms
satisfy the inserter square componentwise. The run must expose a named `jointInserter` abbreviation
and public object/morphism characterization, not merely use the packed category anonymously. The
projection is the ordinary `Inserter.proj` of the packed functors.

Local §1.1.3 supplies `isCardinalAccessibleCategory_pi`, `isCardinalPresentable_pi_iff`, and
`preservesCardinalPresentable_pi'`; the product helpers prove accessibility and chain preservation
for `Functor.pi'`. Selected §2.1.4 A supplies the full ordinary-inserter result, and selected
§2.1.3 remains available for an independent dense/finality packaging.

Current upstream is `a6aa384582d87000366d08332f0d2562829cbe9d`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Both branches start from programme integration
`075df55091dc7e8f2ccfb2076778d5392a56e17e`, which contains selected §2.1.4 A at
`ce288ae6b13dffe001a5bc5dfdc10da3b1c01b7a`. Its source is byte-identical to the independently
checked candidate. No new integrated-tree build is claimed. Fresh exact searches under `api/`
returned zero open inserter or joint-inserter PRs and no inserter Intention; only own #7256 matched
AccessibleLimits. No external action was taken.

Allocated with shared rc2 packages and no full-cache setup:

- Direction A: `pr/joint-inserter-accessible`, `../verify-joint-inserter-accessible`: define the
  canonical joint abbreviation, discharge the packed product hypotheses, and apply ordinary §2.1.4
  directly;
- Direction B: `al/joint-inserter-accessible`, `../verify-joint-inserter-accessible-alt`: use packed
  §2.1.3 finality/density and a top-level `cardinalInd` generator rather than invoking §2.1.4's
  accessibility theorem, with the same public joint API and all five conclusions.

Both must compile the changed module and an ordinary-import consumer covering accessibility, both
presentability directions, both projection-colimit results, conservativity, preservation/reflection,
and a non-vacuity family. No full verifier is authorized in the run. Disk after allocation is 60
GiB free; the 15/10 GiB small-build start/floor rules apply.

Launched `smxzbxrv4` with two `moonshotai/kimi-k3.1-pro` members at maximum reasoning effort,
400 model steps per member and a 720-minute deadline. No candidate, coordinator replay, accepted
solution, full receipt, or external result exists at launch.
