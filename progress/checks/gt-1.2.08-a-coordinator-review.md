# GT1.2.08 Direction A — coordinator acceptance

Candidate `25a9f5b70dec6607beb369f754197301a4a00a32` on `pr/ball-exterior-boundary-sum`, base
`0147d8665127319bb41bc35528494e8f81dd9ced`, adds only the 947-line module
`TauCeti/Geometry/Manifold/Boundary/BallExteriorBoundarySum.lean`, SHA-256
`d54b1431951d56907d01477a69fc10e2224cf20e1b0db14934cd0ebf6b5bf3c9`.

The direct two-region atlas retains original ambient half-space charts away from the radial sphere
and uses radial collar charts on it. All four `C^k` transition families are proved. The intrinsic
boundary is exactly the ambient boundary together with the radial sphere, and
`TauCeti.BallExteriorBoundarySum.diffeomorph` is an actual `C^k` `Diffeomorph` to the disjoint sum.
Interior range proves the components disjoint. Both inverse formulas and both forward regions are
public, with explicit `Nonempty` ambient-boundary input and consumers for both components. No
collar-existence, full-boundary gluing/double API or unmerged previous-target helper is used.

Independent checks passed: copied warning-fatal replay against the recursively computed
**851-module, 5,106-part** closure; the **10,980-job** named build; the ordinary public-import
inverse/disjointness/non-vacuity consumer; direct principal axiom reports containing only
propext/Classical.choice/Quot.sound; and native LocalAxioms (**132 declarations, zero
violations**). Exact source hash, clean worktree and diff-check pass.

Independent Q5 review covered all 72 declarations/abbreviations: maximum declaration span 47
lines and maximum proof measure 41 lines, with nothing over 50. File size 947 lines and maximum
source width 99 columns pass. Scope and reuse searches pass.

This is selected-check acceptance, not full verification or external CI. Direction B remains
active; delivery selection awaits its outcome. Coordinator replay and logs are under
`.scratch/coordinator-review-smxynelea-m1/`.
