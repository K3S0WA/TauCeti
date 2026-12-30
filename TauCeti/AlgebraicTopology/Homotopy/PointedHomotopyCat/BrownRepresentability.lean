/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.ConnectedCWComplex
public import TauCeti.CategoryTheory.HalfExact.Basic
import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CWTriad
import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.Telescope
import TauCeti.CategoryTheory.HalfExact.BrownRepresentability
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import TauCeti.CategoryTheory.Limits.Types.Products

/-!
# Brown representability on connected pointed CW complexes

Let `F` be a contravariant set-valued functor on the pointed homotopy category of connected pointed
CW complexes (`TauCeti.ConnectedPointedCWHomotopyCat`) such that

* `F` takes arbitrary wedge sums to products, and
* `F` takes homotopy pushouts to weak pullbacks.

**Brown's theorem** says that `F` is representable: there are a connected pointed CW complex `K`, in
the same universe, and a *universal class* `u` in `F(K)` such that `f ↦ F(f)(u)` is a bijection
`[X, K]_* → F(X)` for every connected pointed CW complex `X`.

The second condition is `CategoryTheory.Functor.IsHalfExact`. It speaks of all weak pushouts in the
homotopy category, and is equivalent to the Mayer–Vietoris property for CW complexes which are the
union of two subcomplexes
(`TauCeti.ConnectedPointedCWHomotopyCat.isHalfExact_iff_forall_subcomplex`). No condition on the
value at a point is needed: it is a singleton by the condition on wedges, for the empty family
(`TauCeti.ConnectedPointedCWHomotopyCat.nonempty_unique_obj_of_subsingleton`).

The proof applies the abstract theorem
`CategoryTheory.Functor.IsHalfExact.exists_isRepresentedBy` to the spheres of positive dimension.
They detect isomorphisms by Whitehead's theorem, and maps from them to the telescope of a sequence
factor through a stage.

## Main results

* `TauCeti.ConnectedPointedCWHomotopyCat.exists_universal`: Brown representability, with a universal
  class.
* `TauCeti.ConnectedPointedCWHomotopyCat.isRepresentable`: the same with Mathlib's
  `Functor.IsRepresentable`.
* `TauCeti.ConnectedPointedCWHomotopyCat.isRepresentable_iff`: conversely, representable functors
  satisfy both conditions.
* `TauCeti.ConnectedPointedCWHomotopyCat.existsUnique_iso_of_universal`: the representing
  complex and the universal class are unique up to a unique pointed homotopy class of pointed
  homotopy equivalences.

A natural transformation of such functors comes from a unique pointed homotopy class of maps of the
representing complexes: this is `CategoryTheory.Functor.RepresentableBy.homOfNatTrans`.

## References

* E. H. Brown, *Cohomology theories*, Annals of Mathematics 75 (1962), 467.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.E, Theorems 4E.1
  and 4E.2, pp. 448–449.
-/

public section

noncomputable section

universe w u

open CategoryTheory Limits Opposite Set Topology Topology.RelCWComplex

namespace TauCeti.ConnectedPointedCWHomotopyCat

open BasedTopologicalSpace

/-! ### Homotopy pushouts -/

/-- Path-connectedness of pointed CW complexes is invariant under isomorphisms of the pointed
homotopy category. -/
theorem pathConnectedSpace_of_iso {X Y : PointedCWHomotopyCat.{u}} (e : X ≅ Y)
    [PathConnectedSpace X.obj.as.carrier] : PathConnectedSpace Y.obj.as.carrier := by
  obtain ⟨_, _, h⟩ := PointedHomotopyCat.weakEquivalences_iff.1
    ((PointedCWHomotopyCat.isIso_iff_weakEquivalences e.hom).1 inferInstance)
  exact h.pathConnectedSpace_iff.1 ‹_›

/-- **The union of two subcomplexes is a homotopy pushout**: a weak pushout in the homotopy category
of connected pointed CW complexes. -/
theorem isWeakPushout_of_sup_eq_top (X : BasedTopologicalSpace.{u}) [T2Space X.carrier]
    [CWComplex (univ : Set X.carrier)] [Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1)]
    [PathConnectedSpace X.carrier] {A B : CWComplex.Subcomplex (univ : Set X.carrier)}
    [PathConnectedSpace (A : Set X.carrier)] [PathConnectedSpace (B : Set X.carrier)]
    [PathConnectedSpace ((A ⊓ B : CWComplex.Subcomplex (univ : Set X.carrier)) : Set X.carrier)]
    (hA : X.basepoint ∈ A) (hB : X.basepoint ∈ B) (hAB : A ⊔ B = ⊤) :
    IsWeakPushout (ofSubcomplexHomOfLE X (A := A ⊓ B) ⟨hA, hB⟩ inf_le_left)
      (ofSubcomplexHomOfLE X (A := A ⊓ B) ⟨hA, hB⟩ inf_le_right)
      (ofSubcomplexι X A hA) (ofSubcomplexι X B hB) := by
  refine isWeakPushout_iff.2 ⟨toPointedCW.map_injective ?_, fun Z a b h ↦ ?_⟩
  · exact (PointedCWHomotopyCat.ofSubcomplexHomOfLE_comp_ofSubcomplexι X _ inf_le_left).trans
      (PointedCWHomotopyCat.ofSubcomplexHomOfLE_comp_ofSubcomplexι X _ inf_le_right).symm
  · obtain ⟨d, hd, hd'⟩ := PointedCWHomotopyCat.exists_desc_of_sup_eq_top X hA hB hAB
      (toPointedCW.map a) (toPointedCW.map b) (congrArg toPointedCW.map h)
    exact ⟨ofHom (X := ofCWComplex X) d, toPointedCW.map_injective hd,
      toPointedCW.map_injective hd'⟩

/-- Every span of connected pointed CW complexes is isomorphic to `A ⟵ A ∩ B ⟶ B` for path-connected
subcomplexes `A` and `B` of a CW complex `A ∪ B`. -/
theorem exists_connected_subcomplexes_of_span {S T U : ConnectedPointedCWHomotopyCat.{u}}
    (f : S ⟶ T) (g : S ⟶ U) :
    ∃ (X : BasedTopologicalSpace.{u}) (_ : T2Space X.carrier)
      (_ : CWComplex (univ : Set X.carrier))
      (_ : Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1))
      (A B : CWComplex.Subcomplex (univ : Set X.carrier))
      (hA : X.basepoint ∈ A) (hB : X.basepoint ∈ B) (_ : PathConnectedSpace X.carrier)
      (_ : PathConnectedSpace (A : Set X.carrier)) (_ : PathConnectedSpace (B : Set X.carrier))
      (_ : PathConnectedSpace
        ((A ⊓ B : CWComplex.Subcomplex (univ : Set X.carrier)) : Set X.carrier))
      (_ : A ⊔ B = ⊤) (e : ofSubcomplex X (A ⊓ B) ⟨hA, hB⟩ ≅ S) (e₁ : ofSubcomplex X A hA ≅ T)
      (e₂ : ofSubcomplex X B hB ≅ U),
        ofSubcomplexHomOfLE X (A := A ⊓ B) ⟨hA, hB⟩ inf_le_left ≫ e₁.hom = e.hom ≫ f ∧
        ofSubcomplexHomOfLE X (A := A ⊓ B) ⟨hA, hB⟩ inf_le_right ≫ e₂.hom = e.hom ≫ g := by
  obtain ⟨X, _, _, _, A, B, hA, hB, e, e₁, e₂, hAB, hf, hg⟩ :=
    PointedCWHomotopyCat.exists_subcomplexes_of_span (toPointedCW.map f) (toPointedCW.map g)
  have cA : PathConnectedSpace (A : Set X.carrier) := pathConnectedSpace_of_iso e₁.symm
  have cB : PathConnectedSpace (B : Set X.carrier) := pathConnectedSpace_of_iso e₂.symm
  have cAB : PathConnectedSpace
      ((A ⊓ B : CWComplex.Subcomplex (univ : Set X.carrier)) : Set X.carrier) :=
    pathConnectedSpace_of_iso e.symm
  have cX : PathConnectedSpace X.carrier := by
    have h := (isPathConnected_iff_pathConnectedSpace.2 cA).union
      (isPathConnected_iff_pathConnectedSpace.2 cB) ⟨X.basepoint, hA, hB⟩
    rw [← RelCWComplex.Subcomplex.coe_sup, hAB, RelCWComplex.Subcomplex.coe_top] at h
    exact pathConnectedSpace_iff_univ.2 h
  exact ⟨X, _, _, _, A, B, hA, hB, cX, cA, cB, cAB, hAB,
    toPointedCW.preimageIso (X := ofSubcomplex X (A ⊓ B) ⟨hA, hB⟩) e,
    toPointedCW.preimageIso (X := ofSubcomplex X A hA) e₁,
    toPointedCW.preimageIso (X := ofSubcomplex X B hB) e₂,
    toPointedCW.map_injective (by
      rw [Functor.map_comp, Functor.map_comp, Functor.preimageIso_hom, Functor.preimageIso_hom,
        Functor.map_preimage, Functor.map_preimage]
      exact hf),
    toPointedCW.map_injective (by
      rw [Functor.map_comp, Functor.map_comp, Functor.preimageIso_hom, Functor.preimageIso_hom,
        Functor.map_preimage, Functor.map_preimage]
      exact hg)⟩

/-- Every span of connected pointed CW complexes is completed to a weak pushout. -/
instance : HasWeakPullbacks ConnectedPointedCWHomotopyCat.{u}ᵒᵖ :=
  hasWeakPullbacks_op_of_forall_exists_isWeakPushout fun S T U f g ↦ by
    obtain ⟨X, _, _, _, A, B, hA, hB, _, _, _, _, hAB, e, e₁, e₂, hf, hg⟩ :=
      exists_connected_subcomplexes_of_span f g
    refine ⟨_, _, _, (isWeakPushout_of_sup_eq_top X hA hB hAB).of_iso e.symm e₁.symm e₂.symm ?_ ?_⟩
    · simp [← cancel_mono e₁.hom, hf]
    · simp [← cancel_mono e₂.hom, hg]

/-- **Half-exactness is the Mayer–Vietoris property.** A contravariant functor on connected pointed
CW complexes takes homotopy pushouts to weak pullbacks exactly when, for every pointed CW complex
`X` which is the union of subcomplexes `A` and `B` containing the basepoint, with `A`, `B` and
`A ∩ B` path-connected, elements over `A` and `B` which agree over `A ∩ B` come from an element
over `X`. -/
theorem isHalfExact_iff_forall_subcomplex
    (F : ConnectedPointedCWHomotopyCat.{u}ᵒᵖ ⥤ Type w) :
    F.IsHalfExact ↔ ∀ (X : BasedTopologicalSpace.{u}) [T2Space X.carrier]
      [CWComplex (univ : Set X.carrier)]
      [Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1)]
      [PathConnectedSpace X.carrier] (A B : CWComplex.Subcomplex (univ : Set X.carrier))
      [PathConnectedSpace (A : Set X.carrier)] [PathConnectedSpace (B : Set X.carrier)]
      [PathConnectedSpace ((A ⊓ B : CWComplex.Subcomplex (univ : Set X.carrier)) : Set X.carrier)]
      (hA : X.basepoint ∈ A) (hB : X.basepoint ∈ B), A ⊔ B = ⊤ →
      ∀ (a : F.obj (op (ofSubcomplex X A hA))) (b : F.obj (op (ofSubcomplex X B hB))),
        F.map (ofSubcomplexHomOfLE X (A := A ⊓ B) ⟨hA, hB⟩ inf_le_left).op a =
            F.map (ofSubcomplexHomOfLE X (A := A ⊓ B) ⟨hA, hB⟩ inf_le_right).op b →
          ∃ x : F.obj (op (ofCWComplex X)),
            F.map (ofSubcomplexι X A hA).op x = a ∧ F.map (ofSubcomplexι X B hB).op x = b := by
  refine ⟨fun hF X _ _ _ _ A B _ _ _ hA hB hAB a b h ↦
    hF.exists_map_eq (isWeakPushout_of_sup_eq_top X hA hB hAB) a b h, fun h ↦ ?_⟩
  refine .of_forall_span fun S T U f g ↦ ?_
  obtain ⟨X, _, _, _, A, B, hA, hB, _, _, _, _, hAB, e, e₁, e₂, hf, hg⟩ :=
    exists_connected_subcomplexes_of_span f g
  have hP := (isWeakPushout_of_sup_eq_top X hA hB hAB).of_iso (f₁ := f) (g₁ := g) e.symm e₁.symm
    e₂.symm (by simp [← cancel_mono e₁.hom, hf]) (by simp [← cancel_mono e₂.hom, hg])
  refine ⟨_, _, _, hP.w, fun b b' hb ↦ ?_⟩
  obtain ⟨x, hx, hx'⟩ := h X A B hA hB hAB (F.map e₁.hom.op b) (F.map e₂.hom.op b') (by
    simp only [← Functor.map_comp_apply, ← op_comp, hf, hg]
    simp [hb])
  refine ⟨x, ?_, ?_⟩
  · rw [op_comp, Functor.map_comp_apply, hx, ← Functor.map_comp_apply, ← op_comp]
    simp
  · rw [op_comp, Functor.map_comp_apply, hx', ← Functor.map_comp_apply, ← op_comp]
    simp

/-! ### Brown's theorem -/

/-- The condition on wedge sums says that the functor preserves products. -/
theorem preservesLimitsOfShape_discrete {F : ConnectedPointedCWHomotopyCat.{u}ᵒᵖ ⥤ Type w}
    {ι : Type u} (hw : ∀ X : ι → ConnectedPointedCWHomotopyCat.{u},
      Function.Bijective fun (x : F.obj (op (wedge X))) i ↦ F.map (wedgeι X i).op x) :
    PreservesLimitsOfShape (Discrete ι) F := by
  have (Y : ι → ConnectedPointedCWHomotopyCat.{u}ᵒᵖ) :
      PreservesLimit (Discrete.functor Y) F := by
    let X i := (Y i).unop
    have h : IsLimit (Fan.mk (F.obj (op (wedge X))) fun i ↦ F.map (wedgeι X i).op) :=
      ((Types.nonempty_isLimit_fan_iff_bijective _).2 (hw X)).some
    exact preservesLimit_of_preserves_limit_cone (Cofan.IsColimit.op (wedgeIsColimit X))
      ((isLimitMapConeFanMkEquiv F _ _).symm h)
  exact preservesLimitsOfShape_of_discrete F

/-- **The point axiom follows from the wedge axiom**: the value at a point is a singleton. -/
theorem nonempty_unique_obj_of_subsingleton {F : ConnectedPointedCWHomotopyCat.{u}ᵒᵖ ⥤ Type w}
    (hw : ∀ ⦃ι : Type u⦄ (X : ι → ConnectedPointedCWHomotopyCat.{u}),
      Function.Bijective fun (x : F.obj (op (wedge X))) i ↦ F.map (wedgeι X i).op x)
    (X : ConnectedPointedCWHomotopyCat.{u}) [Subsingleton X.obj.as.carrier] :
    Nonempty (Unique (F.obj (op X))) := by
  -- `X` is a retract of the wedge sum `W` of the empty family.
  let W := wedge.{u} fun i : PEmpty.{u + 1} ↦ i.elim
  have hW : Function.Bijective fun (x : F.obj (op W)) (i : PEmpty.{u + 1}) ↦
      F.map (wedgeι (fun i : PEmpty.{u + 1} ↦ i.elim) i).op x := hw _
  let c : W ⟶ X := (wedgeIsColimit _).desc (Cofan.mk X fun i ↦ i.elim)
  let d : X ⟶ W := ObjectProperty.homMk
    (PointedHomotopyCat.quotient.map ⟨ContinuousMap.const _ W.obj.as.basepoint, rfl⟩)
  have hdc : d ≫ c = 𝟙 X := by
    obtain ⟨f, hf⟩ := PointedHomotopyCat.quotient.map_surjective (d ≫ c).hom
    refine ObjectProperty.hom_ext _ (hf.symm.trans ?_)
    rw [show f = 𝟙 X.obj.as from Hom.ext (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _)]
    exact PointedHomotopyCat.quotient.map_id _
  obtain ⟨w, -⟩ := hW.2 fun i ↦ i.elim
  refine ⟨⟨⟨F.map d.op w⟩, fun x ↦ ?_⟩⟩
  have hx : x = F.map d.op (F.map c.op x) := by
    rw [← Functor.map_comp_apply, ← op_comp, hdc]
    simp
  exact hx.trans (congrArg (F.map d.op) (hW.1 (funext fun i ↦ i.elim)))

/-- **Brown representability.** A contravariant set-valued functor `F` on the pointed homotopy
category of connected pointed CW complexes which takes wedge sums to products and homotopy pushouts
to weak pullbacks has a universal class: there are a connected pointed CW complex `K` and
`u ∈ F(K)` such that `f ↦ F(f)(u)` is a bijection `[X, K]_* → F(X)` for every connected pointed CW
complex `X`. -/
theorem exists_universal (F : ConnectedPointedCWHomotopyCat.{u}ᵒᵖ ⥤ Type u)
    (hw : ∀ ⦃ι : Type u⦄ (X : ι → ConnectedPointedCWHomotopyCat.{u}),
      Function.Bijective fun (x : F.obj (op (wedge X))) i ↦ F.map (wedgeι X i).op x)
    (hF : F.IsHalfExact) :
    ∃ (K : ConnectedPointedCWHomotopyCat.{u}) (u : F.obj (op K)),
      ∀ X, Function.Bijective fun f : X ⟶ K ↦ F.map f.op u := by
  have (J : Type u) : PreservesLimitsOfShape (Discrete J) F :=
    preservesLimitsOfShape_discrete fun X ↦ hw X
  have hG : (ObjectProperty.ofObj fun n : ULift.{u} ℕ ↦ sphereSucc.{u} n.down).IsDetecting :=
    isDetecting_ofObj_sphereSucc.of_le
      ((ObjectProperty.ofObj_le_iff _ _).2 fun n ↦ ObjectProperty.ofObj_apply _ (ULift.up n))
  suffices h : ∃ (K : ConnectedPointedCWHomotopyCat.{u}) (u : F.obj (op K)),
      F.IsRepresentedBy u from h.imp fun _ ↦ Exists.imp fun _ h _ ↦ h.map_bijective
  refine hF.exists_isRepresentedBy hG fun D ↦ ?_
  let D' := D ⋙ toPointedCW
  have (n : ℕ) : PathConnectedSpace (D'.obj n).obj.as.carrier := (D.obj n).property.2
  let T : ConnectedPointedCWHomotopyCat.{u} :=
    ofPointedCW (PointedCWHomotopyCat.telescope D')
      (PointedCWHomotopyCat.pathConnectedSpace_telescope D')
  let c : Cocone D := ⟨T, NatTrans.ofSequence
    (fun n ↦ ofHom (Y := T) (PointedCWHomotopyCat.telescopeι D' n)) fun n ↦
      toPointedCW.map_injective ((PointedCWHomotopyCat.map_succ_comp_telescopeι D' n).trans
        (Category.comp_id _).symm)⟩
  refine ⟨c, fun s ↦ ?_, fun n g ↦ ?_⟩
  · obtain ⟨d, hd⟩ := PointedCWHomotopyCat.exists_telescopeCocone_desc D' (toPointedCW.mapCocone s)
    exact ⟨ofHom (X := T) d, fun n ↦ toPointedCW.map_injective (hd n)⟩
  · have : CompactSpace (toPointedCW.obj (sphereSucc.{u} n.down)).obj.as.carrier :=
      inferInstanceAs (CompactSpace (sphereSucc.{u} n.down).obj.as.carrier)
    obtain ⟨m, g', hg⟩ := PointedCWHomotopyCat.exists_comp_telescopeι_eq D' _ (toPointedCW.map g)
    exact ⟨m, ofHom g', toPointedCW.map_injective hg⟩

/-- **Brown representability**, with Mathlib's notion of representable functor. -/
theorem isRepresentable (F : ConnectedPointedCWHomotopyCat.{u}ᵒᵖ ⥤ Type u)
    (hw : ∀ ⦃ι : Type u⦄ (X : ι → ConnectedPointedCWHomotopyCat.{u}),
      Function.Bijective fun (x : F.obj (op (wedge X))) i ↦ F.map (wedgeι X i).op x)
    (hF : F.IsHalfExact) : F.IsRepresentable := by
  obtain ⟨K, u, hu⟩ := exists_universal F hw hF
  exact Functor.RepresentableBy.isRepresentable
    { homEquiv := Equiv.ofBijective _ (hu _)
      homEquiv_comp g f := by simp }

/-- **The hypotheses of Brown's theorem are necessary.** A contravariant set-valued functor on
connected pointed CW complexes is representable exactly when it takes wedge sums to products and
homotopy pushouts to weak pullbacks. For instance `X ↦ [X, S¹]_*` satisfies both conditions. -/
theorem isRepresentable_iff {F : ConnectedPointedCWHomotopyCat.{u}ᵒᵖ ⥤ Type u} :
    F.IsRepresentable ↔
      (∀ ⦃ι : Type u⦄ (X : ι → ConnectedPointedCWHomotopyCat.{u}),
        Function.Bijective fun (x : F.obj (op (wedge X))) i ↦ F.map (wedgeι X i).op x) ∧
          F.IsHalfExact := by
  refine ⟨fun hF ↦ ⟨fun ι X ↦ ⟨fun x y h ↦ ?_, fun x ↦ ?_⟩, ?_⟩, fun h ↦ isRepresentable F h.1 h.2⟩
  all_goals let r := F.representableBy
  · obtain ⟨f, rfl⟩ := r.homEquiv.surjective x
    obtain ⟨g, rfl⟩ := r.homEquiv.surjective y
    refine congrArg r.homEquiv <| (wedgeIsColimit X).hom_ext fun ⟨i⟩ ↦ r.homEquiv.injective ?_
    exact (r.homEquiv_comp _ f).trans ((congrFun h i).trans (r.homEquiv_comp _ g).symm)
  · let d := (wedgeIsColimit X).desc (Cofan.mk _ fun i ↦ r.homEquiv.symm (x i))
    refine ⟨r.homEquiv d, funext fun i ↦ (r.homEquiv_comp _ d).symm.trans ?_⟩
    rw [show wedgeι X i ≫ d = r.homEquiv.symm (x i) from (wedgeIsColimit X).fac _ ⟨i⟩,
      Equiv.apply_symm_apply]
  · exact (Functor.isHalfExact_yoneda _).of_iso r.toIso

/-- **Uniqueness of the representing complex.** Two universal classes of the same functor correspond
under a unique isomorphism of the pointed homotopy category, that is a pointed homotopy equivalence
which is unique up to pointed homotopy. -/
theorem existsUnique_iso_of_universal {F : ConnectedPointedCWHomotopyCat.{u}ᵒᵖ ⥤ Type w}
    {K K' : ConnectedPointedCWHomotopyCat.{u}} {u : F.obj (op K)} {u' : F.obj (op K')}
    (hu : ∀ X, Function.Bijective fun f : X ⟶ K ↦ F.map f.op u)
    (hu' : ∀ X, Function.Bijective fun f : X ⟶ K' ↦ F.map f.op u') :
    ∃! e : K ≅ K', F.map e.hom.op u' = u := by
  obtain ⟨f, hf : F.map f.op u' = u⟩ := (hu' K).2 u
  obtain ⟨g, hg : F.map g.op u = u'⟩ := (hu K').2 u'
  refine ⟨⟨f, g, (hu K).1 (by simp [hf, hg]), (hu' K').1 (by simp [hf, hg])⟩, hf, fun e he ↦ ?_⟩
  exact Iso.ext ((hu' K).1 (he.trans hf.symm))

end TauCeti.ConnectedPointedCWHomotopyCat
