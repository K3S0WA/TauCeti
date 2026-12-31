# State: transparent objects and invertibility of the S-matrix

Branch `claude/smatrix-transparent`, commit 17e0680d984910cdd13d04159e86421317e7a9c8, on main at 454fb9bf9e6.
Target: BraidedFusionAndModularData §3.3 (first criterion), input for §1.2.

## Proved

- `isUnit_sMatrix_iff_forall_transparent`: over an algebraically closed field of characteristic 0, the S-matrix of a braided spherical fusion category is invertible iff the unit is the only transparent simple object. In any characteristic: iff also the global dimension D is nonzero.
- A simple class b with (S d)_b ≠ 0 is transparent (any characteristic, no unitarity). If D ≠ 0, b is transparent iff S_bj = d_b d_j for all j.
- The handle slide in a braided pivotal fusion category, from `Center.averageHom`: unit of forget ⊣ induction, induced morphism, counit of induction ⊣ forget.

## Open

- A trivial transparent centre as an equivalence C′ ≃ Vec_k, and the rank formula of EGNO Theorem 8.20.7 (§3.3).
- Factorizability (§1.2): C ⊠ C^rev → Z(C) is an equivalence iff the unit is the only transparent simple object.
- Whether D ≠ 0 can be dropped in the criterion in characteristic p. Expected through factorizability, since then Z(C) is semisimple; not checked.

## Next step

The rank formula: `sum_rightDim_smul_leftPartialTrace_whiskerRight_comp_braiding` and the transparency criterion give S d as the vector D d on transparent classes and 0 elsewhere; with `sMatrix_mul_sMatrix_apply` this computes S² for any C with D ≠ 0.
