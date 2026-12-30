# Note-24 part B launch — compact-open comparison and smooth families

## Mandatory assignment/exclusion check

Source read before launch: `claude-notes` `71bb5753df36`, note 24 A.3 and B.

- A.3 expressly says **not to start GT3.2.14 or any §3.3 row**. Those branches are preserved:
  GT3.2.14 is parked with partial helper `d28663714643`; GT3.3.01 is outside the claim at
  `558e0263c3e7`. No further work is assigned to either or to §3.3. TauCetiRoadmap#285 is also off
  limits.
- B.1 assigns **GT3.1.06–GT3.1.11 together** and B.2 assigns **GT3.2.03–GT3.2.06 together**.
- B.3 (GT3.1.28, GT3.1.38, GT3.2.13) is not launched now: it follows acceptance of B.1/B.2.
- TauCetiRoadmap#8011 is open, assigned to `K3S0WA`, and its `Next` section lists exactly these
  three bundles: the compact-open comparison and zero-dimensional embedding; smooth-adjoint
  characterization, a counterexample and strict topology comparison; and the signed-count/degree-one
  components/reference-subgroup bundle. The two launched rows are inside the assignment and outside
  every exclusion.
- Current public PR checks found no exact `ofSmoothFamily`, GT3.1.08 or GT3.2.06 hit. The two
  `compact-open`/`Diffeomorph` hits are #73220 (regular projective quadrics) and #67560
  (Leray–Hirsch), unrelated to these statements.

## Exact current base

Upstream main is `addc90d241877d5c6b91cbe09b4d502bc85bd91c`, Lean `v4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Only unrelated Geometry files changed since the previous
base. Both worktrees are clean at that commit and symlink `.lake/packages` to the project's matching
shared cache.

- `verify-gt-compact-open`, branch `gt/compact-open-comparison`.
- `verify-gt-smooth-family-topology`, branch `gt/smooth-family-topology`.

## Direction A — bundle 1: GT3.1.06–GT3.1.11

Treat all six rows as one future PR. For the forgetful map from `Diff(M)` with weak Whitney topology
to `C(M,M)` with compact-open topology:

1. Continuity and injectivity: use `ContMDiffMap.forgetManifoldWeakWhitney` and
   `Diffeomorph.toContMDiffMap_injective`, not one-line wrappers as separate results. Generalize to
   `M ≃ₘ^n⟮I,J⟯ N` if the actual proof permits it.
2. Main comparison: for nonempty compact `M`, the map is a topological embedding exactly in
   dimension zero, with the positive- and zero-dimensional directions stated separately and with
   their weakest correct hypotheses.
3. Positive-dimensional counterexample: in a chart with cutoff `b = 1` near the centre and small
   `c > 0`, use `x ↦ x + c ε b(x) sin(x₁/ε) e₁`. For small `c`, every `ε ≤ 1` gives a
   diffeomorphism; it tends uniformly to the identity as `ε → 0`, while its first derivative at the
   centre stays `1 + c` in direction `e₁`. Show the topology differs already for `n = 1`.
4. Dimension zero: prove the weak-Whitney topology is discrete, the compact-open-induced topology
   is discrete, and the forgetful map is a topological embedding. Keep the two discreteness proofs
   distinct rather than identifying the topologies by assumption. Use the existing permutation-group
   API `Diffeomorph.mulEquivPermOfDiscreteTopology`.

Include the required `S¹` higher-derivative counterexample and `S⁰` check as non-vacuity evidence.

## Direction B — bundle 2: GT3.2.03–GT3.2.06

Treat all four rows as one future PR.

1. Characterize `Diffeomorph.ofSmoothFamily` as a bijection onto precisely the continuous families
   whose adjoint is jointly smooth. Use `.ofSmoothFamily_apply` and continuous uncurrying, not the
   positive continuity theorem alone.
2. Give the explicit non-smooth-adjoint counterexample `F(t,z) = exp(i |t|) z` on the circle:
   continuous into `Diff(S¹)` but not jointly smooth in `t`, detected by evaluation.
3. Prove compact-open topology on smooth families is coarser than the joint weak-Whitney `C^∞`
   topology of their adjoints.
4. Prove strictness using `F_k(θ,z) = exp(i sin(kθ)/k) z` on `S¹ × S¹`: it tends to the identity
   in `C(S¹, Diff(S¹))`, while `∂_θ F_k(0,z) = i z` for every `k`. Separate the positive comparison
   from non-continuity of the inverse comparison.

Do not use GT3.2.14's homotopic approximation theorem for any of these statements.

## Shared boundaries and verification

Read `AGENTS.md`, the note's exact statements, and all relevant complete sources before choosing
file/namespace/public interface. Commit only `TauCeti/` changes with the configured author. No
`Sorry`, custom axioms, `native_decide`, `set_option`, anonymous examples, library consumers, or
weakened statements. Keep additions under 3,000 and each new file under 1,250 lines.

Use the pinned wrapper with absolute paths and `TMPDIR=repo/.scratch`; never system Lean. Build only
changed modules and actual direct importers, with at least 15 GiB before builds and never below 10.
No full-library build or full verifier. Supply ordinary-import consumers, source/external
warning-fatal replays, exact-base scoped lint, native scoped axiom and module-system checks,
principal standard-only axiom reports, statement/name reuse searches and Q1–Q5 including private
helpers, declaration spans at most 50 and lines at most 100. Finish at a clean exact committed head
with exact files/hashes and a candid remaining-gap report.

No push, PR, issue, comment, external CI claim, GT3.2.14 or §3.3 work, Roadmap#285 activity, other
roadmap row, r3 edit, or AL §1.2.3–§1.2.5 work. Do not edit coordinator records, another worktree,
scripts, `.github/`, the lakefile or dependency pins. Refresh the safety bundle after every accepted
commit.
