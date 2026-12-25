# Non-strict hom-estimate launch

- Ultramath: `smy3ew8jd`, one `moonshotai/kimi-k3.1-pro` member, maximum reasoning,
  400 steps, 720 minutes, budget 800.
- Exact allocated base: `9dff0d6ae301400ef6b9519cfd9f56e77dc5e523`, including the accepted
  strict-obstruction source.
- Branch: `pr/cardinal-hom-bound-le` in `verify-transfinite-projective`.
- Success: prove `Cardinal.mk (X ⟶ Y) ≤ μ^λ` at the source's existential regular threshold and
  use it in the right-lifting assembly. This is not Simpson's strict Corollary 8.1.7, which is
  false under GCH, and essential smallness alone is not sufficient.
- Corrected concatenation `smy3any9l` continues independently. No full verifier, push, PR, issue
  or comment is authorized. Disk at launch: 19 GiB available.
