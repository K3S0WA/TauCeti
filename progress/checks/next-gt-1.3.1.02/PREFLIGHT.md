# GT1.3.1.02 preflight — excellent Morse functions on compact triads

Canonical `GeometricTopology/README.md:436–442` requires every compact triad `(W; V₀, V₁)` to carry
a smooth function `f : W → [0,1]` with `f⁻¹(0)=V₀`, `f⁻¹(1)=V₁`, no critical point on a boundary
neighbourhood, Morse nondegeneracy on the interior, and pairwise-distinct critical values. The empty
boundary case must be handled by rescaling boundaryless existence. This is the full existence
statement, not only approximation of an already supplied Morse triad function.

## Hold and current-main audit

The earlier collar candidate GT1.1.05 was not started. Intention #285 remains open with the binding
`administrative-hold` label for collar-specific prerequisites and full-boundary gluing; its comments
contain an expiry and later claim, not release of that administrative hold. The collar and
full-boundary-gluing rows are therefore excluded. GT1.3.1.02 is the first unheld ready row in the
programme's prescribed order.

Current upstream is `f9802ec39baeab2b2ea2a70fd4ddd52bf02e3cae`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. Since the Cat base, upstream landed
`TauCeti/Geometry/Manifold/Morse/Triad/Excellent.lean` at commit
`f517df7775f54b9edce1ea6d9aed89814da36308` (#18386). Its
`IsTriadFunction.exists_isTriadFunction_isExcellent` separates critical values and approximates an
**existing** Morse triad function while fixing a boundary neighbourhood; the file also handles the
empty-boundary case. It does not construct the required initial Morse triad function on every compact
triad, so it does not close this target and must be reused rather than reproved.

The relative approximation theorem
`ContMDiffMap.exists_isMorseOn_hasCompactSupport_sub_compl` remains available, together with the
collar/interior APIs and the boundaryless existence/density results. Exact open-PR searches for
`excellent Morse`, `pairwise-distinct critical values` and `exists_isMorseOn` returned zero. Exact
Intention searches for `excellent Morse` and `compact triad` returned zero. No full existence
declaration was found in the older source or in the declarations added by the landed file.

## Allocated routes

- Direction A: `pr/excellent-triad`, `../verify-excellent-triad`;
- Direction B: `al/excellent-triad`, `../verify-excellent-triad-alt`.

Both are clean at the exact base with canonical shared packages. A constructs the initial function by
collar interpolation, applies relative interior Morse approximation while preserving a closed collar,
then invokes the landed critical-value separation theorem. B independently develops an
interior-first/global-Morse construction with the same boundary exactness and uses the landed
separation result, without merely restating it. Both must cover arbitrary boundary partitions and the
empty-boundary case, prove the initial function as well as pairwise-distinct critical values, and
provide an ordinary public-import consumer. No collar/full-gluing work may enter either package.
Disk at allocation is 79 GiB. Launch follows now.
