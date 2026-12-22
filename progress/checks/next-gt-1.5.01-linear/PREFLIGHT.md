# GT1.5.01 corrected restart — linear comparison at the endpoint

The initial GT1.5.01 task incorrectly required literal endpoint identifications. Two independently
checked Lean counterexamples (`abe436b3697550` and `5adaf92572f9`) prove that identity and
reflection on the trivial real line are genuine tubular neighborhoods for one core but admit no
open-total-domain, slice-injective isotopy with those literal endpoints. They are accepted only as
counterexamples, not as positive deliveries.

Reinhard Schultz, *The Isotopy Extension Theorem*, pp. 5–6,
https://math.ucr.edu/~res/math260s10/isotopyextension.pdf, states uniqueness with `g = Φ H_1` for
a smooth vector-bundle isomorphism `Φ` and presents the same reflection obstruction. The corrected
run retains this exact endpoint law. `Φ` is explicit homeomorphism/diffeomorphism data,
fibre-preserving and a linear equivalence on each fibre; it need not be isotopic to the identity.
The identity/reflection consumer must exhibit `Φ` rather than avoid it.

Base remains `4439b07132087ce79efeeea6c9398909eb6a6baf`, Lean `4.38.0-rc2`, Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. The earlier exact PR/Intention searches returned zero.
`PontryaginThom/Independence.lean` already supplies `isOpenEmbedding_zeroSectionRescale` and
`HasTransitionFDeriv`, so the corrected work consumes the existing Alexander-linearization API
instead of rebuilding it.

Allocated new branches directly from main, without depending on either counterexample commit:

- Direction A: `pr/tubular-uniqueness-linear`, `../verify-tubular-uniqueness-linear`, framed-tube
  Alexander linearization and tubular-field packaging;
- Direction B: `al/tubular-uniqueness-linear`, `../verify-tubular-uniqueness-linear-alt`, a weakest
  faithful fibrewise-linear comparison and zero-section/isotopy-extension construction.

Launched `smxyw00k6` with two Kimi/max members, 400 steps and 720 minutes. GT1.5.02/03/06 and the
held GT1.2.05 collar row remain out of scope.
