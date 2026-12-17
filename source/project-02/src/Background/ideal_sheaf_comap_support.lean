import Mathlib

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace ideal_sheaf_smooth_resolution

noncomputable section

def ideal_sheaf_data_comap {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : X.IdealSheafData) :
    X'.IdealSheafData :=
  Z.comap f

theorem ideal_sheaf_data_comap_eq {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : X.IdealSheafData) :
    ideal_sheaf_data_comap f Z = Z.comap f := rfl

def ideal_sheaf_data_complement_support {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData) :
    ((J.comap f).subscheme).Opens :=
  (J.comap f).subschemeι ⁻¹ᵁ (Z.comap f).support.compl

theorem ideal_sheaf_data_complement_support_eq {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData) :
    ideal_sheaf_data_complement_support f Z J =
      (J.comap f).subschemeι ⁻¹ᵁ (Z.comap f).support.compl := rfl

def ideal_sheaf_data_complement_support_morphism {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData) :
    (ideal_sheaf_data_complement_support f Z J).toScheme ⟶ X' :=
  (ideal_sheaf_data_complement_support f Z J).ι ≫ (J.comap f).subschemeι

theorem ideal_sheaf_data_complement_support_morphism_eq {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData) :
    ideal_sheaf_data_complement_support_morphism f Z J =
      (ideal_sheaf_data_complement_support f Z J).ι ≫ (J.comap f).subschemeι := rfl

def ideal_sheaf_data_ker_of_morphism {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData) :
    X'.IdealSheafData :=
  (ideal_sheaf_data_complement_support_morphism f Z J).ker

theorem ideal_sheaf_data_ker_of_morphism_eq {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData) :
    ideal_sheaf_data_ker_of_morphism f Z J = (ideal_sheaf_data_complement_support_morphism f Z J).ker := rfl

def ideal_sheaf_data_pushforward {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) : Y.IdealSheafData :=
  (I.subschemeι ≫ f).ker

theorem ideal_sheaf_data_pushforward_eq {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) :
    ideal_sheaf_data_pushforward f I = (I.subschemeι ≫ f).ker := rfl

private theorem lift_factors_through_pi {X Y Z : Scheme.{u}} (f : X ⟶ Z) [IsClosedImmersion f] (g : Y ⟶ Z)
    (h : Scheme.Hom.ker f ≤ Scheme.Hom.ker g) : IsClosedImmersion.lift f g h ≫ f = g := by
  simp

private theorem mono_pullback_ker_inequality {X Y W Z : Scheme.{u}} (f : X ⟶ Y) [Mono f] (g : Z ⟶ Y)
    (ι : W ⟶ X) (m : Z ⟶ W) (hfac : m ≫ ι ≫ f = g) :
    Scheme.Hom.ker ι ≤ Scheme.Hom.ker (pullback.fst f g) := by
  have hu : pullback.snd f g ≫ m ≫ ι = pullback.fst f g := by
    rw [← cancel_mono f]
    simp only [Category.assoc]
    rw [hfac, pullback.condition]
  rw [← hu]
  exact le_trans (Scheme.Hom.le_ker_comp m ι)
    (Scheme.Hom.le_ker_comp (pullback.snd f g) (m ≫ ι))

theorem pushforward_comap_eq_id_closed_immersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] (I : X.IdealSheafData) :
    ((I.subschemeι ≫ f).ker).comap f = I := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι]
  refine le_antisymm (Scheme.IdealSheafData.comap_map_le I f) ?_
  have hle : Scheme.Hom.ker (I.subschemeι ≫ f) ≤ Scheme.Hom.ker (I.map f).subschemeι :=
    le_of_eq (by
      rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_comp,
        Scheme.IdealSheafData.ker_subschemeι])
  have hcomap : (I.map f).comap f =
      Scheme.Hom.ker (pullback.fst f (I.map f).subschemeι) := rfl
  rw [hcomap]
  refine le_trans (le_of_eq (Scheme.IdealSheafData.ker_subschemeι I).symm) ?_
  exact mono_pullback_ker_inequality f (I.map f).subschemeι I.subschemeι
    (IsClosedImmersion.lift (I.subschemeι ≫ f) (I.map f).subschemeι hle)
    (lift_factors_through_pi (I.subschemeι ≫ f) (I.map f).subschemeι hle)

theorem pushforward_comap_eq_id_closed_immersion_def {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]
    (I : X.IdealSheafData) : (ideal_sheaf_data_pushforward f I).comap f = I :=
  pushforward_comap_eq_id_closed_immersion f I

def ideal_sheaf_data_pullback_eq_ideal_sheaf_smooth_resolution {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData)
    (J' : X'.IdealSheafData) : Prop :=
  ideal_sheaf_data_comap f Z * J' = J.comap f

theorem ideal_sheaf_data_pullback_eq_iff {X' X : Scheme.{u}} (f : X' ⟶ X) (Z J : X.IdealSheafData)
    (J' : X'.IdealSheafData) :
    ideal_sheaf_data_pullback_eq_ideal_sheaf_smooth_resolution f Z J J' ↔ ideal_sheaf_data_comap f Z * J' = J.comap f := Iff.rfl

theorem comap_le_transform {X X₁ : Scheme.{u}} (p : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    D.comap p ≤ ideal_sheaf_data_ker_of_morphism p Z D := by
  rw [ideal_sheaf_data_ker_of_morphism_eq, ideal_sheaf_data_complement_support_morphism_eq]
  have h := Scheme.Hom.le_ker_comp (ideal_sheaf_data_complement_support p Z D).ι (D.comap p).subschemeι
  rwa [Scheme.IdealSheafData.ker_subschemeι] at h

private theorem ideal_le_on_affine_open {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (U : X.affineOpens) : I.ideal U ≤ J.ideal U := h U

private theorem unit_mul_eq_zero_imp_eq_zero {R : Type u} [CommRing R] {v t : R}
    (frame_derivative_formula : IsUnit v) (h : v * t = 0) : t = 0 := by
  obtain ⟨u, rfl⟩ := frame_derivative_formula
  have h1 : (↑u⁻¹ : R) * ((u : R) * t) = 0 := by rw [h, mul_zero]
  rwa [← mul_assoc, Units.inv_mul, one_mul] at h1

private theorem section_vanishes_if_all_germs_zero {X : Scheme.{u}} (V : X.Opens) (s : Γ(X, V))
    (hs : ∀ (w : ↥X) (hw : w ∈ V), (X.presheaf.germ V w hw).hom s = 0) : s = 0 := by
  refine TopCat.Presheaf.section_ext X.sheaf V s 0 ?_
  intro w hw
  rw [map_zero]
  exact hs w hw

private theorem germ_is_unit_on_basic_open {X : Scheme.{u}} {V : X.Opens}
    (a : Γ(X, V)) (y : ↥X) (hy : y ∈ V) (h : y ∈ X.basicOpen a) :
    IsUnit ((X.presheaf.germ V y hy).hom a) :=
  (X.mem_basicOpen a y hy).mp h

private theorem exists_section_nonvanishing_outside_support {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) (y : ↥X) (hy : y ∈ U.1) (hI : y ∉ I.support) :
    ∃ a ∈ I.ideal U, y ∈ X.basicOpen a := by
  by_contra hcon
  push Not at hcon
  refine hI ((Scheme.IdealSheafData.mem_support_iff_of_mem hy).mpr ?_)
  rw [Scheme.mem_zeroLocus_iff]
  intro f hf
  exact hcon f hf

private theorem germ_commutes_with_stalk_map {X W : Scheme.{u}} (f : W ⟶ X) (U : X.Opens) (x : Γ(X, U))
    (w : ↥W) (hw : w ∈ f ⁻¹ᵁ U) :
    (W.presheaf.germ (f ⁻¹ᵁ U) w hw).hom ((f.app U).hom x)
      = (f.stalkMap w).hom ((X.presheaf.germ U (f.base w) hw).hom x) := by
  have h := Scheme.Hom.germ_stalkMap f U w hw
  have h3 : (Scheme.Hom.app f U ≫ W.presheaf.germ (f ⁻¹ᵁ U) w hw).hom x
      = (X.presheaf.germ U (f.base w) hw ≫ Scheme.Hom.stalkMap f w).hom x := by
    rw [h]
  exact h3

private theorem product_of_ideal_sections_in_product_ideal {X : Scheme.{u}} (I J : X.IdealSheafData)
    (U : X.affineOpens) {a x : Γ(X, U.1)} (ha : a ∈ I.ideal U) (hx : x ∈ J.ideal U) :
    a * x ∈ (I * J).ideal U := by
  have h5 : (I * J).ideal U = I.ideal U * J.ideal U := by
    rw [Scheme.IdealSheafData.ideal_mul]
    rfl
  rw [h5]
  exact Ideal.mul_mem_mul ha hx

private theorem ideal_containment_via_composition {X S : Scheme.{u}} (ι : S ⟶ X) (W : S.Opens)
    (Z' J : X.IdealSheafData) (h : Z' * J ≤ Scheme.Hom.ker ι)
    (hW : ∀ w : ↥(W.toScheme), (W.ι ≫ ι).base w ∉ Z'.support) :
    J ≤ Scheme.Hom.ker (W.ι ≫ ι) := by
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
  intro U x hx
  rw [RingHom.mem_ker]
  refine section_vanishes_if_all_germs_zero ((W.ι ≫ ι) ⁻¹ᵁ U.1) _ ?_
  intro w hw
  obtain ⟨a, haI, hab⟩ :=
    exists_section_nonvanishing_outside_support Z' U ((W.ι ≫ ι).base w) hw (hW w)
  have hmul : a * x ∈ (Z' * J).ideal U := product_of_ideal_sections_in_product_ideal Z' J U haI hx
  have hax : a * x ∈ (Scheme.Hom.ker ι).ideal U := ideal_le_on_affine_open h U hmul
  have k_nonneg : a * x ∈ RingHom.ker (((W.ι ≫ ι).app U.1).hom) :=
    Scheme.IdealSheafData.ideal_ofIdeals_le _ U
      (ideal_le_on_affine_open (Scheme.Hom.le_ker_comp W.ι ι) U hax)
  have h0 : ((W.ι ≫ ι).app U.1).hom (a * x) = 0 := RingHom.mem_ker.mp k_nonneg
  have h2 : ((W.ι ≫ ι).stalkMap w).hom
      ((X.presheaf.germ U.1 ((W.ι ≫ ι).base w) hw).hom (a * x)) = 0 := by
    rw [← germ_commutes_with_stalk_map (W.ι ≫ ι) U.1 (a * x) w hw, h0, map_zero]
  rw [map_mul, map_mul] at h2
  rw [germ_commutes_with_stalk_map (W.ι ≫ ι) U.1 x w hw]
  refine unit_mul_eq_zero_imp_eq_zero ?_ h2
  exact IsUnit.map ((W.ι ≫ ι).stalkMap w).hom
    (germ_is_unit_on_basic_open a ((W.ι ≫ ι).base w) hw hab)

theorem le_transform_of_product_le_comap {X X₁ : Scheme.{u}} (p : X₁ ⟶ X)
    (Z D : X.IdealSheafData) (J : X₁.IdealSheafData)
    (h : ideal_sheaf_data_comap p Z * J ≤ D.comap p) :
    J ≤ ideal_sheaf_data_ker_of_morphism p Z D := by
  rw [ideal_sheaf_data_comap_eq] at h
  rw [ideal_sheaf_data_ker_of_morphism_eq, ideal_sheaf_data_complement_support_morphism_eq, ideal_sheaf_data_complement_support_eq]
  refine ideal_containment_via_composition (D.comap p).subschemeι
    ((TopologicalSpace.Opens.map (D.comap p).subschemeι.base).obj (Z.comap p).support.compl)
    (Z.comap p) J ?_ ?_
  · rw [Scheme.IdealSheafData.ker_subschemeι]
    exact h
  · intro w
    exact w.2

theorem pullback_eq_implies_le_transform {X X₁ : Scheme.{u}} (p : X₁ ⟶ X)
    (Z D : X.IdealSheafData) (J : X₁.IdealSheafData)
    (h : ideal_sheaf_data_pullback_eq_ideal_sheaf_smooth_resolution p Z D J) :
    J ≤ ideal_sheaf_data_ker_of_morphism p Z D :=
  le_transform_of_product_le_comap p Z D J
    (le_of_eq ((ideal_sheaf_data_pullback_eq_iff p Z D J).mp h))

end

end ideal_sheaf_smooth_resolution
