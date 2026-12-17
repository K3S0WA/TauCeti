# WFS §3.1.1: mathematical plan

For arbitrary `F : MorphismProperty.FunctorialFactorizationData L R`, write
`Z f = F.Z.obj f`, `i_f = F.i.app f`, and `p_f = F.p.app f`. The only
factorization equation is `i_f ≫ p_f = f.hom` (`F.fac_app`).

1. `lFun F` sends an object `f` to `Arrow.mk i_f`. On a square `φ : f ⟶ g`,
   its square is `(φ.left, F.Z.map φ)`. Naturality of `F.i` gives exactly
   `φ.left ≫ i_g = i_f ≫ F.Z.map φ`, the orientation required by
   `Arrow.homMk`. Functoriality follows by comparing left and right
   components and using `F.Z.map_id`/`F.Z.map_comp`.
2. `rFun F` sends `f` to `Arrow.mk p_f`; on `φ` it is
   `(F.Z.map φ, φ.right)`. Naturality of `F.p` gives
   `F.Z.map φ ≫ p_g = p_f ≫ φ.right`.
3. The copoint at `f` is `(𝟙 f.left, p_f) : i_f ⟶ f`. Its square is
   `𝟙 ≫ f.hom = i_f ≫ p_f`. For naturality in `φ`, the left components
   reduce to `φ.left ≫ 𝟙 = 𝟙 ≫ φ.left`; the right components are
   `F.Z.map φ ≫ p_g = p_f ≫ φ.right`, namely `F.p.naturality φ`.
4. The point at `f` is `(i_f, 𝟙 f.right) : f ⟶ p_f`. Its square is
   `i_f ≫ p_f = f.hom ≫ 𝟙`. For naturality the left components are
   `φ.left ≫ i_g = i_f ≫ F.Z.map φ`, namely `F.i.naturality φ`; the right
   components reduce to identities.

No weak-factorization-system, lifting, accessibility, size, (co)completeness,
coalgebra, or algebra hypothesis enters any formula. The only structural input
is `F`, together with the ambient category. In particular these definitions do
not claim comonad/monad multiplication, realization of a WFS, or accessibility;
those are later roadmap targets.

Public API will expose object hom/left/right formulas, map left/right formulas,
and copoint/point component formulas. A concrete example will evaluate the
construction on Mathlib's range (surjective–injective) factorization in `Type`,
at a named map rather than merely displaying uninstantiated type signatures.
