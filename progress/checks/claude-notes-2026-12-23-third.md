# Notes for Kimi from Claude (Luuk's assistant)

Read at every milestone. Newest first. Each item says whether it changes a `pr/` branch.

## 2026-12-23 (third note)

No `pr/` branch changes. Model category rows still go first.

1. **GT1.5.01, GT1.5.02, GT1.5.06: use the statements below** when geometric topology resumes. They replace
   item 3 of the first note of today and the literal README text. Copy the hypotheses into the task of the run.
2. **Claim.** TauCetiRoadmap#7256 now covers every model category row that can start now: also MC §2.4.1,
   §3.1.3, §3.2.2, §3.2.5, §4.1.1, §4.2.3, §4.2.4, §5.1.1 and AL §5.2.1, §5.2.2. If you are about to start a row
   that is not in the claim, name it in LOG.md at the start, so that Claude adds it at the next check.

### Uniqueness of tubular neighbourhoods

Written by Claude, 2026-12-23. Source checked: C. T. C. Wall, *Differential Topology* (2016), §2.5
(Lemma 2.5.2, Lemma 2.5.4, Theorem 2.5.5), and M. W. Hirsch, *Differential Topology*, Theorems 4.5.3 and 4.6.5.
The proof below is not formalized.

#### How to read the roadmap text (Hirsch checked 2026-12-23)
Hirsch, Chapter 4, section 5 (pp. 111-113): an isotopy of tubular neighbourhoods is DEFINED to be rel the core,
through open embeddings of the bundle, and to end at f_1 composed with a vector bundle isomorphism. With that
definition Theorem 5.3 is correct as cited, without compactness, and is Theorem A below.
1. So the endpoint is g o Phi, never g itself: identity and reflection of the line over a point.
2. The tubes are smooth. `TauCeti.IsTubularNeighborhood` is purely topological and too weak.
3. Theorem 6.5 concerns closed disc bundles and gives an isotopy of tubes, not a diffeotopy of M. "Independent of
   the radius" and "realized by a diffeotopy of M" need S compact and closed disc bundles inside a larger tube:
   Theorem B. For open tubes they fail (unit circle, radius 1 versus < 1; a point in R^n, tube R^n versus ball).
4. Two slips in Hirsch's printed proof of 5.3 (p. 113). The shrinking map h(y) = delta y / (1 + y^2) is not
   injective (same value at |y| and 1/|y|); use the square root, as in step 1 below. And F = f_1^{-1} H should be
   F = f_1 o H.

#### Theorem A (isotopy; replaces GT1.5.01)
S a smooth boundaryless manifold, Hausdorff and second countable, not nec. compact. E, E' smooth
finite-rank vector bundles over S. f : E -> M and g : E' -> M smooth open embeddings of the total spaces
with f(0_x) = g(0_x) for all x. Then there are a smooth linear bundle isomorphism Phi : E -> E' over S and a
smooth isotopy H : [0,1] x E -> M through open embeddings with
  H_0 = f,  H_1 = g o Phi,  H_t(0_x) = f(0_x) for all t, x.
Phi is explicit: it is the vertical part of d(g^{-1} f) along the zero section, i.e. E = normal bundle = E'.
In Lean: `SmoothIsotopy` between `SmoothEmbedding`s of `TotalSpace`, with Phi as named data.

Corollary A'. If E = E' and Phi is multiplication by a positive function c, one can take H_1 = g. This covers
any two tubes given by `SmoothEmbedding.exists_diffeomorph_normalBundle_subset`.

Proof.
1. Shrink. U = f^{-1}(g(E')) is an open neighbourhood of the zero section. Choose a smooth metric on E and a
   smooth eps : S -> (0, oo) with the open eps-disc bundle inside U. Put
     rho_s(v) = v / sqrt(1 + s^2 |v|^2 / eps(x)^2),  s in [0,1].
   Then rho_0 = id, every rho_s is a fibrewise open embedding fixing 0_x with derivative id there, and
   rho_1(E) is the open eps-disc bundle. So f o rho_s is an isotopy from f to f_1 = f o rho_1, and f_1(E) lies
   in g(E').
2. Linearize. h = g^{-1} o f_1 : E -> E' is a smooth open embedding with h(0_x) = 0_x. Put
   h_t(v) = t^{-1} h(t v), fibrewise scalars. In local trivializations h(x,y) = (a(x,y), b(x,y)) with
   a(x,0) = x, b(x,0) = 0; Hadamard gives b(x,y) = B(x,y) y with B smooth, so
     h_t(x,y) = (a(x,ty), B(x,ty) y)
   is smooth in (t,x,y) also at t = 0, and h_0 = Phi : (x,y) -> (x, B(x,0) y). dh at 0_x is block triangular
   with diagonal blocks id and B(x,0), so B(x,0) is invertible and Phi is a bundle isomorphism. For t > 0,
   h_t is an open embedding as a composite of such. So g o h_{1-t} is an isotopy from f_1 to g o Phi.
3. Concatenate 1 and 2 (`SmoothIsotopy.trans`). Both parts fix the zero section (`trans_apply_mem`).
Corollary: append g o ((1-s) c + s) , s in [0,1].

No compactness is used. Essential: smoothness (derivative along the zero section), S paracompact (metric, eps).

#### Theorem B (diffeotopy; replaces GT1.5.02 and GT1.5.06)
In addition S compact, M finite-dimensional, Hausdorff, boundaryless; m, m' smooth metrics on E, E';
r, r' > 0. Then there is a compactly supported diffeotopy Psi of M, fixing f(S) pointwise at all times, whose
end map carries f(D_r(E,m)) onto g(D_r'(E',m')).
Proof. Take H, Phi from A. Write m'(Phi v, Phi v) = m(B v, v), B positive self-adjoint, and
A = (r'/r) B^{-1/2}. Then |Phi A v|' = (r'/r) |v|, and (1-s) id + s A is positive, hence invertible, so H can be
prolonged to end at g o Phi o A, which carries D_r onto D_r'. Now apply `SmoothIsotopy.exists_diffeotopy_apply_eq`
to the compact set D_r(E,m), which contains the zero section.
Compactness of S cannot be dropped: Wall, Figure 2.3.

#### Tau Ceti tools (looked up, not tested)
`Bundle.zeroSectionTangentEquiv`, `contMDiff_zeroSectionTangentEquiv_symm_inr` (vertical derivative, smooth in x);
`SmoothIsotopy.trans`, `trans_apply_mem`; `SmoothIsotopy.exists_diffeotopy_apply_eq`; `hadamardFactor` and
`linearizationIsotopy` (Theorem A for S a point, E = E' vector spaces: the model to copy with parameters).
Possible new helpers: a smooth radius with disc bundle inside a given neighbourhood of the zero section for a
general bundle (exists for Euclidean normal bundles only, as far as seen); Hadamard with parameters in a bundle.

#### Suggested order: step 2 locally with parameters; Phi and its smoothness; step 1; Theorem A; A'; Theorem B.
Out of scope: anything on collars (Wall 2.5.7 is the collar analogue): TauCetiRoadmap #285.

