# GT1.2.01 coordinator review — `smxvwansj/m2`

## Verdict

Accepted as an uncompiled, source-supported bounded construction plan. This is not a theorem proof,
receipt, canonical file or published branch. `smxvwansj` ended with both the manual-atlas and
bounded-bicollar plans accepted.

## Exact evidence

- Audit: `.ultramath/smxvwansj/m2/BoundedBallExteriorAudit.md`, SHA-256
  `fcdbe3e3b81b7c754c2d840328fbc60e609b5da34d300e1a5fdfbddeeca8ce0b`.
- Research draft: `.ultramath/smxvwansj/m2/BoundedBallExteriorDirect.draft.lean`, SHA-256
  `ccc0515151d3a821008160d0c49c2980a0a4813cdcc4d636f5d160ec6ea21b12`.
- Actual roadmap path: `TauCetiRoadmap/GeometricTopology/README.md`, commit 499e97f3, lines
  324–351 (the report omitted the first path component; MISTAKES 180).
- Tau Ceti: 352ad0f9ef3c32897803a9a5485c3d714919d2a0; Lean 4.38.0-rc1, Mathlib 59eeb892.

## Source and mathematical checks

The proposed radial map applies `e` only after mapping into its given open ball of radius
`R=1+δ`. Thus it never invents an extension to full Euclidean space and never substitutes the
existing generic `ballExterior` carrier. The carrier is exactly the complement of the bounded
image of the open unit ball.

For `a=(sqrt(R²−1))⁻¹` and `R>1`, independent SymPy calculation checked `a>0`,
`R²a²/(1+a²)=1`, and `R²s²−(1+s²)=(R²−1)s²−1`. The supplied `univBall_apply` then computes the
radius exactly: at the zero slice it is one, nonnegative exponential times give radii at least one,
and membership in the bounded source makes them strictly below `R`. Parameter spheres of every
dimension are normalized by the norm-on-sphere calculation, so no connectedness premise or
exclusion of `m=0` is introduced.

The pinned `univBall`, `sphereBicollar`, local-diffeomorphism, compact-image and `sideChartedSpace`
sources support the proposed topology and regularity composition. In particular,
`isManifold_sideChartedSpace` has explicit collar/collar, collar/interior, interior/collar and
interior/interior cases. The zero-slice image and compact closed-ball source support the respective
exact boundary set and the openness needed away from the sphere. The radial domain therefore
represents the actual `1≤r<R` portion of the bounded complement rather than an arbitrary tubular
neighbourhood.

## Remaining obligations

The draft retains 11 exact `sorry` obligations; none is accepted as discharged. In addition all
non-placeholder terms and wrapper coercions still need elaboration. Exact chart-source formulas,
the polar witnesses, the literal-`n` wrappers, warning-fatal builds, consumer/axiom checks and the
complete Q1–Q5 package review remain future work at the matching pins. Four available overlap
proofs are cited, but this does not turn the unassembled construction into a proof. General
collars, full-boundary gluing, isotopy and later roadmap enhancements are outside this narrow audit.
