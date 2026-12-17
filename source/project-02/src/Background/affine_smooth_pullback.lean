import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.blowup_factorization
import Background.smooth_subscheme_covering
import Background.affine_space_evaluation
import Background.affine_open_ideal_vars
import Background.kahler_differential_basis
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.affine_scheme_ideal_maps
import Background.ideal_sheaf_pullback
import Background.noetherian_affine_morphisms
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace ideal_sheaf_smooth_resolution

section not_algebraically_independent_wrt_bound

variable {k K : Type u} [Field k] [Field K] {φ : CommRingCat.of k ⟶ CommRingCat.of K}
  {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of K)}
  {f : Y ⟶ X}

theorem is_affine_hom_of_pullback (hsq : IsPullback q f (Spec.map φ) p) :
    AlgebraicGeometry.IsAffineHom f := by
  have hφ : AlgebraicGeometry.IsAffineHom (Spec.map φ) := inferInstance
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsAffineHom) hsq hφ

theorem smooth_of_pullback [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) :
    AlgebraicGeometry.Smooth q := by
  have hp : AlgebraicGeometry.Smooth p := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @AlgebraicGeometry.Smooth)
    hsq.flip hp

def coeffs_to_global_section (g : Y ⟶ X) {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m) :
    ULift.{u} (Fin m) → Γ(↑(g ⁻¹ᵁ U), ⊤) :=
  fun i => (g ⁻¹ᵁ U).topIso.inv.hom ((g.appLE U (g ⁻¹ᵁ U) le_rfl).hom (c.mv_polynomial_var_image i.down))

theorem eval_covering_map_eq_top_iso_composition (g : Y ⟶ X) {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    (i : ULift.{u} (Fin m)) :
    coeffs_to_global_section g c i =
      (g ⁻¹ᵁ U).topIso.inv.hom ((g.appLE U (g ⁻¹ᵁ U) le_rfl).hom (c.mv_polynomial_var_image i.down)) :=
  rfl

private theorem presheaf_map_identity_of_identity_op {Z : Scheme.{u}} {A : (Z.Opens)ᵒᵖ} (g : A ⟶ A) :
    Z.presheaf.map g = 𝟙 _ := by
  obtain rfl : g = 𝟙 A := Subsingleton.elim g (𝟙 A)
  exact Z.presheaf.map_id A

private theorem appLE_top_eq_appTop_ideal_sheaf_smooth_resolution_4 {Z W : Scheme.{u}} (g : Z ⟶ W)
    (e : (⊤ : Z.Opens) ≤ g ⁻¹ᵁ ⊤) : g.appLE ⊤ ⊤ e = g.appTop := by
  have h1 : Z.presheaf.map (homOfLE e).op = 𝟙 Γ(Z, ⊤) := presheaf_map_identity_of_identity_op _
  calc g.appLE ⊤ ⊤ e = g.app ⊤ ≫ Z.presheaf.map (homOfLE e).op := rfl
    _ = g.appTop := by rw [h1]; exact Category.comp_id _

private theorem top_iso_inv_equals_appLE {Z : Scheme.{u}} (A : Z.Opens)
    (e : (⊤ : A.toScheme.Opens) ≤ A.ι ⁻¹ᵁ A) : A.ι.appLE A ⊤ e = A.topIso.inv := by
  simp
  exact AlgebraicGeometry.Scheme.presheaf_map_eq_of_opens_eq _ _ _

private theorem appLE_composition_compatibility_ideal_sheaf_smooth_resolution_3 {X₁ X₂ X₃ : Scheme.{u}} (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃)
    {A : X₃.Opens} {B : X₂.Opens} {C : X₁.Opens} (e₁ : B ≤ b ⁻¹ᵁ A) (e₂ : C ≤ a ⁻¹ᵁ B)
    (e₃ : C ≤ (a ≫ b) ⁻¹ᵁ A) :
    b.appLE A B e₁ ≫ a.appLE B C e₂ = (a ≫ b).appLE A C e₃ := by
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem resLE_appTop_commutes_with_topIso {Z W : Scheme.{u}} (g : Z ⟶ W) {A : W.Opens}
    {B : Z.Opens} (e : B ≤ g ⁻¹ᵁ A) (r : B.toScheme ⟶ A.toScheme) (hr : r ≫ A.ι = B.ι ≫ g)
    (x : Γ(W, A)) :
    r.appTop.hom (A.topIso.inv.hom x) = B.topIso.inv.hom ((g.appLE A B e).hom x) := by
  have eA : (⊤ : A.toScheme.Opens) ≤ A.ι ⁻¹ᵁ A := by intro z _; exact z.2
  have eB : (⊤ : B.toScheme.Opens) ≤ B.ι ⁻¹ᵁ B := by intro z _; exact z.2
  have h_top_le_preimage_2 : (⊤ : B.toScheme.Opens) ≤ r ⁻¹ᵁ (⊤ : A.toScheme.Opens) := by simp
  have eval_one_plus_three_sum_twelve : (⊤ : B.toScheme.Opens) ≤ (B.ι ≫ g) ⁻¹ᵁ A := by intro z _; exact e z.2
  have eval_one_neg_three_sum_twelve : (⊤ : B.toScheme.Opens) ≤ (r ≫ A.ι) ⁻¹ᵁ A := by rw [hr]; exact eval_one_plus_three_sum_twelve
  have hgen : ∀ m₁ m₂ : B.toScheme ⟶ W, m₁ = m₂ →
      ∀ (k₁ : (⊤ : B.toScheme.Opens) ≤ m₁ ⁻¹ᵁ A) (k₂ : (⊤ : B.toScheme.Opens) ≤ m₂ ⁻¹ᵁ A),
        m₁.appLE A ⊤ k₁ = m₂.appLE A ⊤ k₂ := by
    rintro m₁ m₂ rfl _ _
    rfl
  have key : A.topIso.inv ≫ r.appTop = g.appLE A B e ≫ B.topIso.inv := by
    rw [← top_iso_inv_equals_appLE A eA, ← top_iso_inv_equals_appLE B eB,
      ← appLE_top_eq_appTop_ideal_sheaf_smooth_resolution_4 r h_top_le_preimage_2, appLE_composition_compatibility_ideal_sheaf_smooth_resolution_3 r A.ι eA h_top_le_preimage_2 eval_one_neg_three_sum_twelve,
      appLE_composition_compatibility_ideal_sheaf_smooth_resolution_3 B.ι g e eB eval_one_plus_three_sum_twelve]
    exact hgen _ _ hr eval_one_neg_three_sum_twelve eval_one_plus_three_sum_twelve
  have h2 := congrArg (fun ψ : Γ(W, A) ⟶ Γ(B.toScheme, ⊤) => ψ.hom x) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  exact h2

theorem etale_of_pullback_covering (hsq : IsPullback q f (Spec.map φ) p)
    {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m) :
    AlgebraicGeometry.Etale
      (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (coeffs_to_global_section f c)) := by
  have h_mul_le_left_2 : (f ∣_ U) ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f := morphismRestrict_ι f U
  have card_product_le_bound : IsPullback (f ∣_ U) (f ⁻¹ᵁ U).ι U.ι f := isPullback_morphismRestrict f U
  have is_pullback_square : IsPullback ((f ⁻¹ᵁ U).ι ≫ q) (f ∣_ U) (Spec.map φ) (U.ι ≫ p) :=
    card_product_le_bound.flip.paste_horiz hsq
  have over_field : AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (coeffs_to_global_section f c)
      ≫ affine_space_structure_morphism K m = (f ⁻¹ᵁ U).ι ≫ q := AffineSpace.homOfVector_over _ _
  have hmo : AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) ≫ affine_space_structure_morphism k m
      = affine_space_structure_morphism K m ≫ Spec.map φ := by simp
  have clipped_square : IsPullback (affine_space_structure_morphism K m)
      (AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)) (Spec.map φ) (affine_space_structure_morphism k m) :=
    (AffineSpace.isPullback_map (n := ULift.{u} (Fin m)) (Spec.map φ)).flip
  have hL2 : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (coeffs_to_global_section f c)
        ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)) ≫ affine_space_structure_morphism k m
      = (f ⁻¹ᵁ U).ι ≫ q ≫ Spec.map φ := by
    rw [Category.assoc, hmo, ← Category.assoc, over_field, Category.assoc]
  have valuation_compat : ((f ∣_ U) ≫ c.map) ≫ affine_space_structure_morphism k m = (f ⁻¹ᵁ U).ι ≫ f ≫ p := by
    rw [Category.assoc, c.tale_chart_commute, ← Category.assoc, h_mul_le_left_2, Category.assoc]
  have affine_hom_section : AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (coeffs_to_global_section f c)
      ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) = (f ∣_ U) ≫ c.map := by
    refine AffineSpace.hom_ext ?_ ?_
    · refine hL2.trans ?_
      rw [hsq.w]
      exact valuation_compat.symm
    · intro i
      have unitary_inverse_product : (AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
          = AffineSpace.coord (Spec (CommRingCat.of K)) i := by simp
      have h_log_height_eq_3 : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q)
            (coeffs_to_global_section f c)).appTop.hom
              (AffineSpace.coord (Spec (CommRingCat.of K)) i)
          = coeffs_to_global_section f c i :=
        AffineSpace.homOfVector_appTop_coord _ _ i
      have hc : c.map.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i)
          = U.topIso.inv.hom (c.mv_polynomial_var_image i.down) := by
        rw [tale_chart_data.eq_algebraMap_X]
        exact (CommRingCat.inv_hom_apply ..).symm
      simp only [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
        RingHom.comp_apply]
      rw [unitary_inverse_product, h_log_height_eq_3, hc, eval_covering_map_eq_top_iso_composition]
      exact (resLE_appTop_commutes_with_topIso (A := U) (B := f ⁻¹ᵁ U) f le_rfl (f ∣_ U) h_mul_le_left_2
        (c.mv_polynomial_var_image i.down)).symm
  have is_pullback_4 : IsPullback
      (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (coeffs_to_global_section f c)
        ≫ affine_space_structure_morphism K m) (f ∣_ U) (Spec.map φ) (c.map ≫ affine_space_structure_morphism k m) := by
    rw [over_field, c.tale_chart_commute]
    exact is_pullback_square
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Etale) (is_pullback_4.of_right affine_hom_section clipped_square).flip c.etale_map

def tale_chart_data.pullback_covering {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    (hsq : IsPullback q f (Spec.map φ) p) : tale_chart_data q (f ⁻¹ᵁ U) m :=
  tale_chart_data.polynomial_eval_map q (f ⁻¹ᵁ U) (coeffs_to_global_section f c)
    (etale_of_pullback_covering hsq c)

theorem tale_chart_data.pullback_covering_map_eq_homOfVector {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    (hsq : IsPullback q f (Spec.map φ) p) :
    (c.pullback_covering hsq).map =
      AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (coeffs_to_global_section f c) :=
  tale_chart_data.tale_chart_of_affine_space_hom_map_eq q (f ⁻¹ᵁ U) (coeffs_to_global_section f c)
    (etale_of_pullback_covering hsq c)

private theorem topIso_inv_resLE_appTop_eq_appLE_topIso_inv {A B : Scheme.{u}} (g : B ⟶ A) {U : A.Opens}
    {V : B.Opens} (hgU : V ≤ g ⁻¹ᵁ U) :
    U.topIso.inv ≫ (g.resLE U V hgU).appTop = g.appLE U V hgU ≫ V.topIso.inv := by
  rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Iso.inv_hom_id_assoc]

private theorem resLE_appTop_hom_commutes {A B : Scheme.{u}} (g : B ⟶ A) {U : A.Opens}
    {V : B.Opens} (hgU : V ≤ g ⁻¹ᵁ U) (x : Γ(A, U)) :
    (g.resLE U V hgU).appTop.hom (U.topIso.inv.hom x)
      = V.topIso.inv.hom ((g.appLE U V hgU).hom x) := by
  have h := congrArg (fun u : Γ(A, U) ⟶ Γ(V.toScheme, ⊤) => CommRingCat.Hom.hom u x)
    (topIso_inv_resLE_appTop_eq_appLE_topIso_inv g hgU)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  exact h

theorem tale_chart_data.pullback_covering_map_compatibility {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    (hsq : IsPullback q f (Spec.map φ) p) :
    (c.pullback_covering hsq).map ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) =
      f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ c.map := by
  rw [tale_chart_data.pullback_covering_map_eq_homOfVector c hsq]
  apply AffineSpace.hom_ext
  · simp [hsq.w, tale_chart_data.tale_chart_commute]
  · intro i
    have hc : c.map.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = U.topIso.inv.hom (c.mv_polynomial_var_image i.down) := by
      rw [tale_chart_data.eq_algebraMap_X]
      exact (CommRingCat.inv_hom_apply ..).symm
    have hL : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (coeffs_to_global_section f c) ≫
          AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = coeffs_to_global_section f c i := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop]
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      rw [AffineSpace.map_appTop_coord]
      exact AffineSpace.homOfVector_appTop_coord _ _ _
    have hR : (f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ c.map).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = coeffs_to_global_section f c i := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop]
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      rw [hc, eval_covering_map_eq_top_iso_composition]
      exact resLE_appTop_hom_commutes f le_rfl (c.mv_polynomial_var_image i.down)
    exact hL.trans hR.symm

@[simp] theorem tale_chart_data.pullback_covering_eval_simp {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    (hsq : IsPullback q f (Spec.map φ) p) (j : Fin m) :
    (c.pullback_covering hsq).mv_polynomial_var_image j = (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom (c.mv_polynomial_var_image j) := by
  have h1 := AffineSpace.homOfVector_appTop_coord ((f ⁻¹ᵁ U).ι ≫ q) (coeffs_to_global_section f c)
    (ULift.up j : ULift.{u} (Fin m))
  rw [tale_chart_data.eq_algebraMap_X, tale_chart_data.pullback_covering_map_eq_homOfVector, h1,
    eval_covering_map_eq_top_iso_composition f c (ULift.up j : ULift.{u} (Fin m))]
  exact CommRingCat.hom_inv_apply ..

private theorem presheaf_map_diagram_commutes {Z : Scheme.{u}} {A B C D : (Z.Opens)ᵒᵖ}
    (g₁ : A ⟶ B) (g₂ : B ⟶ C) (g₃ : A ⟶ D) (g₄ : D ⟶ C) (x : Z.presheaf.obj A) :
    (Z.presheaf.map g₂).hom ((Z.presheaf.map g₁).hom x)
      = (Z.presheaf.map g₄).hom ((Z.presheaf.map g₃).hom x) := by
  have h1 : (Z.presheaf.map g₂).hom ((Z.presheaf.map g₁).hom x)
      = (Z.presheaf.map (g₁ ≫ g₂)).hom x := by
    rw [Functor.map_comp]; rfl
  have h2 : (Z.presheaf.map g₄).hom ((Z.presheaf.map g₃).hom x)
      = (Z.presheaf.map (g₃ ≫ g₄)).hom x := by
    rw [Functor.map_comp]; rfl
  rw [h1, h2, AlgebraicGeometry.Scheme.presheaf_map_eq_of_opens_eq Z (g₁ ≫ g₂) (g₃ ≫ g₄)]

private theorem appLE_factors_through_presheaf_map {Z W : Scheme.{u}} (g : Z ⟶ W) (A : W.Opens)
    (B C : Z.Opens) (e : B ≤ g ⁻¹ᵁ A) (hCB : C ≤ B) (hCA : C ≤ g ⁻¹ᵁ A) :
    g.appLE A C hCA = g.appLE A B e ≫ Z.presheaf.map (homOfLE hCB).op := by
  have hL : g.appLE A C hCA = g.app A ≫ Z.presheaf.map (homOfLE hCA).op := rfl
  have hR : g.appLE A B e = g.app A ≫ Z.presheaf.map (homOfLE e).op := rfl
  have is_unit_preserved_under_ring_map : Z.presheaf.map ((homOfLE e).op ≫ (homOfLE hCB).op)
      = Z.presheaf.map (homOfLE hCA).op :=
    AlgebraicGeometry.Scheme.presheaf_map_eq_of_opens_eq _ _ _
  rw [hL, hR, Category.assoc, ← Functor.map_comp, is_unit_preserved_under_ring_map]

theorem local_covering_lift_exists (hsq : IsPullback q f (Spec.map φ) p)
    {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m) (y : ↥Y) (hy : f.base y ∈ U) :
    ∃ (V : Y.Opens) (hV : V ≤ f ⁻¹ᵁ U) (c' : tale_chart_data q V m),
      IsAffineOpen V ∧ y ∈ V ∧
        ∀ j : Fin m, c'.mv_polynomial_var_image j = (f.appLE U V hV).hom (c.mv_polynomial_var_image j) := by
  have y_in_invertible_opens : y ∈ (f ⁻¹ᵁ U : Y.Opens) := hy
  obtain ⟨V, h_affine_open_4, hyV, h_mem_nhds_2⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset y_in_invertible_opens
  have hV : V ≤ f ⁻¹ᵁ U := h_mem_nhds_2
  refine ⟨V, hV, (c.pullback_covering hsq).restrict_embedding_to_smaller_subalgebra hV, h_affine_open_4, hyV, fun j => ?_⟩
  have happ : f.appLE U V hV
      = f.appLE U (f ⁻¹ᵁ U) le_rfl ≫ Y.presheaf.map (homOfLE hV).op :=
    appLE_factors_through_presheaf_map f U (f ⁻¹ᵁ U) V le_rfl hV hV
  have h2 : (f.appLE U V hV).hom (c.mv_polynomial_var_image j)
      = (Y.presheaf.map (homOfLE hV).op).hom
          ((f.appLE U (f ⁻¹ᵁ U) le_rfl).hom (c.mv_polynomial_var_image j)) := by
    rw [happ]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [tale_chart_data.restriction_compatible_with_sheaf_map (c.pullback_covering hsq) hV j,
    tale_chart_data.pullback_covering_eval_simp c hsq j]
  exact h2.symm

private theorem ideal_trivial_of_global_section_trivial {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : D.ideal ⟨V, hV⟩ = ⊤) :
    ideal_sheaf_data_restrict D V = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro z _
    exact z.2
  apply AlgebraicGeometry.Scheme.IdealSheafData.ext_of_isAffine
  rw [ideal_sheaf_data_restrict_eq_comap,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1, hD, Ideal.map_top]
  simp

private theorem ideal_sheaf_top_on_affine_open {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : ideal_sheaf_data_restrict D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro z _
    exact z.2
  have hD' : D.comap V.ι = ⊤ := by
    rw [← ideal_sheaf_data_restrict_eq_comap]
    exact hD
  have h1 : Ideal.map (V.ι.appLE V ⊤ e1).hom (D.ideal ⟨V, hV⟩) = ⊤ := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1, hD']
    simp
  rw [top_iso_inv_equals_appLE] at h1
  have fiber_product_construction : (V.topIso.hom.hom).comp (V.topIso.inv.hom) = RingHom.id _ := by
    rw [← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id]
  have h2 : Ideal.map V.topIso.hom.hom (Ideal.map V.topIso.inv.hom (D.ideal ⟨V, hV⟩))
      = D.ideal ⟨V, hV⟩ := by
    rw [Ideal.map_map, fiber_product_construction, Ideal.map_id]
  rw [h1, Ideal.map_top] at h2
  exact h2.symm

theorem pullback_preserves_covering_property (hsq : IsPullback q f (Spec.map φ) p)
    (E : List X.IdealSheafData) (y : ↥Y) (hy : locally_split_by_chart p E (f.base y)) :
    locally_split_by_chart q (E.map fun D => D.comap f) y := by
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := hy.elim_2
  obtain ⟨W, hW, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, hVW, c', h_affine_open_4, hyV, hypothesis_name⟩ :=
    local_covering_lift_exists hsq (c.restrict_embedding_to_smaller_subalgebra hWU) y hxW
  refine intro_2 ⟨V, hyV, m, c', a, ?_, ?_, ?_⟩
  · intro i hi j hj t h1 h2
    simp only [List.length_map] at hi hj
    exact hinj i hi j hj t h1 h2
  · intro i hi hai
    have h_lt_length_2 : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'h_lt_length_2).comap f := by simp
    rw [hgi]
    have h1 : ideal_sheaf_data_restrict (E[i]'h_lt_length_2) W = ⊤ :=
      section_top_restriction_top (E[i]'h_lt_length_2) hWU (hnone i h_lt_length_2 hai)
    have h2 : (E[i]'h_lt_length_2).ideal ⟨W, hW⟩ = ⊤ :=
      ideal_sheaf_top_on_affine_open hW (E[i]'h_lt_length_2) h1
    refine ideal_trivial_of_global_section_trivial h_affine_open_4 ((E[i]'h_lt_length_2).comap f) ?_
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict (E[i]'h_lt_length_2) f
      ⟨W, hW⟩ ⟨V, h_affine_open_4⟩ hVW, h2, Ideal.map_top]
  · intro i hi t hai
    have h_lt_length_2 : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'h_lt_length_2).comap f := by simp
    rw [hgi]
    have h1 : ideal_sheaf_data_restrict (E[i]'h_lt_length_2) W = (c.restrict_embedding_to_smaller_subalgebra hWU).pullback_ideal {t} :=
      section_restriction_compat hWU c (E[i]'h_lt_length_2) {t} (hsome i h_lt_length_2 t hai)
    have h2 : (E[i]'h_lt_length_2).ideal ⟨W, hW⟩
        = Ideal.span ((c.restrict_embedding_to_smaller_subalgebra hWU).mv_polynomial_var_image '' ((({t} : Finset (Fin m))) : Set (Fin m))) :=
      tale_chart_data.ideal_sheaf_data_span (c.restrict_embedding_to_smaller_subalgebra hWU) hW (E[i]'h_lt_length_2) {t} h1
    refine ideal_sheaf_data_from_span h_affine_open_4 c' ((E[i]'h_lt_length_2).comap f) {t} ?_
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_span (E[i]'h_lt_length_2) f
      ⟨W, hW⟩ ⟨V, h_affine_open_4⟩ hVW _ h2]
    congr 1
    rw [Set.image_image]
    exact Set.image_congr fun j _ => (hypothesis_name j).symm

theorem pullback_preserves_smoothness_of_ideal [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) (E : List X.IdealSheafData) (hE : tale_covering_condition p E)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    ideal_sheaf_smooth_over_field q (D.comap f) := by
  obtain ⟨i, hi, h_eisenstein_data⟩ := List.mem_iff_getElem.1 hD
  refine ideal_sheaf_data_property_from_local_condition (D.comap f) ?_
  intro y
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ :=
    (((tale_covering_condition_iff p E).1 hE).2 (f.base y)).elim_2
  obtain ⟨W, affine_open_image, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, hVW, c', h_affine_open_4, hyV, hypothesis_name⟩ :=
    local_covering_lift_exists hsq (c.restrict_embedding_to_smaller_subalgebra hWU) y hxW
  have hcomap : (D.comap f).ideal ⟨V, h_affine_open_4⟩
      = Ideal.map (f.appLE W V hVW).hom (D.ideal ⟨W, affine_open_image⟩) :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict D f ⟨W, affine_open_image⟩
      ⟨V, h_affine_open_4⟩ hVW
  refine ⟨V, hyV, m, c', ?_⟩
  cases hai : a i with
  | none =>
      left
      have h1 := hnone i hi hai
      rw [h_eisenstein_data] at h1
      have h2 : ideal_sheaf_data_restrict D W = ⊤ := section_top_restriction_top D hWU h1
      have h3 : D.ideal ⟨W, affine_open_image⟩ = ⊤ := ideal_sheaf_top_on_affine_open affine_open_image D h2
      rw [h3, Ideal.map_top] at hcomap
      exact ideal_trivial_of_global_section_trivial h_affine_open_4 (D.comap f) hcomap
  | some t =>
      right
      refine ⟨t, ?_⟩
      have h1 := hsome i hi t hai
      rw [h_eisenstein_data] at h1
      have h2 : ideal_sheaf_data_restrict D W = (c.restrict_embedding_to_smaller_subalgebra hWU).pullback_ideal {t} :=
        section_restriction_compat hWU c D {t} h1
      have h3 : D.ideal ⟨W, affine_open_image⟩
          = Ideal.span ((c.restrict_embedding_to_smaller_subalgebra hWU).mv_polynomial_var_image '' ((({t} : Finset (Fin m)) : Finset (Fin m)) :
              Set (Fin m))) :=
        tale_chart_data.ideal_sheaf_data_span (c.restrict_embedding_to_smaller_subalgebra hWU) affine_open_image D {t} h2
      refine ideal_sheaf_data_from_span h_affine_open_4 c' (D.comap f) {t} ?_
      rw [hcomap, h3, Ideal.map_span, Set.image_image]
      exact congrArg Ideal.span (Set.image_congr fun j _ => (hypothesis_name j).symm)

theorem pullback_preserves_smoothness_witness_list [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) (E : List X.IdealSheafData) (hE : tale_covering_condition p E) :
    tale_covering_condition q (E.map fun D => D.comap f) := by
  rw [tale_covering_condition_iff]
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D₀, h_eventually_2, rfl⟩ := hD
    exact pullback_preserves_smoothness_of_ideal hsq E hE D₀ h_eventually_2
  · intro y
    exact pullback_preserves_covering_property hsq E y
      (((tale_covering_condition_iff p E).1 hE).2 (f.base y))

private theorem ideal_sheaf_top_comap {A B : Scheme.{u}} (g : A ⟶ B) {W : B.Opens}
    (hW : IsAffineOpen W) {V : A.Opens} (hV : IsAffineOpen V) (e : V ≤ g ⁻¹ᵁ W)
    (D : B.IdealSheafData) (hD : ideal_sheaf_data_restrict D W = ⊤) :
    ideal_sheaf_data_restrict (D.comap g) V = ⊤ := by
  refine ideal_trivial_of_global_section_trivial hV (D.comap g) ?_
  rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict D g ⟨W, hW⟩ ⟨V, hV⟩ e,
    ideal_sheaf_top_on_affine_open hW D hD, Ideal.map_top]

private theorem comap_section_matches_under_embedding {A B : Scheme.{u}} {pair_nb_condition galois_lattice_torsion : Type u} [Field pair_nb_condition]
    [Field galois_lattice_torsion] {pB : B ⟶ Spec (CommRingCat.of pair_nb_condition)} {analytic_apply_shift : A ⟶ Spec (CommRingCat.of galois_lattice_torsion)}
    (g : A ⟶ B) {W : B.Opens} (hW : IsAffineOpen W) {V : A.Opens} (hV : IsAffineOpen V)
    (e : V ≤ g ⁻¹ᵁ W) {n : ℕ} (power_of_two_bound_approximation_framework : tale_chart_data pB W n) (base_exp_two_b_pow_b : tale_chart_data analytic_apply_shift V n)
    (hypothesis_name : ∀ j : Fin n, base_exp_two_b_pow_b.mv_polynomial_var_image j = (g.appLE W V e).hom (power_of_two_bound_approximation_framework.mv_polynomial_var_image j))
    (D : B.IdealSheafData) (T : Finset (Fin n)) (hD : ideal_sheaf_data_restrict D W = power_of_two_bound_approximation_framework.pullback_ideal T) :
    ideal_sheaf_data_restrict (D.comap g) V = base_exp_two_b_pow_b.pullback_ideal T := by
  have h_deformation : D.ideal ⟨W, hW⟩ = Ideal.span (power_of_two_bound_approximation_framework.mv_polynomial_var_image '' (T : Set (Fin n))) :=
    tale_chart_data.ideal_sheaf_data_span power_of_two_bound_approximation_framework hW D T hD
  refine ideal_sheaf_data_from_span hV base_exp_two_b_pow_b (D.comap g) T ?_
  rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict D g ⟨W, hW⟩ ⟨V, hV⟩ e,
    h_deformation, Ideal.map_span, Set.image_image]
  exact congrArg Ideal.span (Set.image_congr fun j _ => (hypothesis_name j).symm)

theorem pullback_preserves_strong_generation (hsq : IsPullback q f (Spec.map φ) p)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (morphism_evaluation_at_points : locally_generated_by_chart p Z E) :
    locally_generated_by_chart q (Z.comap f) (E.map fun D => D.comap f) := by
  refine intro_3 ?_
  intro y hy
  have hx : f.base y ∈ Z.support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hy
    exact hy
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hZU⟩ := morphism_evaluation_at_points.elim_2 hx
  obtain ⟨W, affine_open_image, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, h_approx_bound_11, c', h_affine_open_4, hyV, hypothesis_name⟩ :=
    local_covering_lift_exists hsq (c.restrict_embedding_to_smaller_subalgebra hWU) y hxW
  refine ⟨V, hyV, m, c', a, S, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t h1 h2
    exact hinj i (by simpa using hi) j (by simpa using hj) t h1 h2
  · intro i hi hai
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'hi').comap f := by simp
    rw [hgi]
    exact ideal_sheaf_top_comap f affine_open_image h_affine_open_4 h_approx_bound_11 _
      (section_top_restriction_top _ hWU (hnone i hi' hai))
  · intro i hi t hai
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'hi').comap f := by simp
    rw [hgi]
    exact comap_section_matches_under_embedding f affine_open_image h_affine_open_4 h_approx_bound_11 (c.restrict_embedding_to_smaller_subalgebra hWU) c' hypothesis_name _ {t}
      (section_restriction_compat hWU c _ {t} (hsome i hi' t hai))
  · exact comap_section_matches_under_embedding f affine_open_image h_affine_open_4 h_approx_bound_11 (c.restrict_embedding_to_smaller_subalgebra hWU) c' hypothesis_name Z S
      (section_restriction_compat hWU c Z S hZU)

end not_algebraically_independent_wrt_bound

section Chosen

theorem base_change_pullback_square {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K) :
    IsPullback (pullback.snd p (Spec.map φ)) (pullback.fst p (Spec.map φ)) (Spec.map φ) p :=
  (IsPullback.of_hasPullback p (Spec.map φ)).flip

theorem smooth_base_change_ideal_sheaf_smooth_resolution {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K) :
    AlgebraicGeometry.Smooth (pullback.snd p (Spec.map φ)) :=
  smooth_of_pullback (base_change_pullback_square p φ)

theorem local_chart_lift_under_base_change {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m) (y : ↥(pullback p (Spec.map φ)))
    (hy : (pullback.fst p (Spec.map φ)).base y ∈ U) :
    ∃ (V : (pullback p (Spec.map φ)).Opens) (hV : V ≤ pullback.fst p (Spec.map φ) ⁻¹ᵁ U)
      (c' : tale_chart_data (pullback.snd p (Spec.map φ)) V m),
      IsAffineOpen V ∧ y ∈ V ∧
        ∀ j : Fin m,
          c'.mv_polynomial_var_image j = ((pullback.fst p (Spec.map φ)).appLE U V hV).hom (c.mv_polynomial_var_image j) :=
  local_covering_lift_exists (base_change_pullback_square p φ) c y hy

theorem base_change_preserves_covering {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (y : ↥(pullback p (Spec.map φ)))
    (hy : locally_split_by_chart p E ((pullback.fst p (Spec.map φ)).base y)) :
    locally_split_by_chart (pullback.snd p (Spec.map φ))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) y :=
  pullback_preserves_covering_property (base_change_pullback_square p φ) E y hy

theorem base_change_preserves_smoothness_list {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E) :
    tale_covering_condition (pullback.snd p (Spec.map φ))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) :=
  pullback_preserves_smoothness_witness_list (base_change_pullback_square p φ) E hE

theorem base_change_smoothness_element {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E) (D : X.IdealSheafData) (hD : D ∈ E) :
    ideal_sheaf_smooth_over_field (pullback.snd p (Spec.map φ)) (D.comap (pullback.fst p (Spec.map φ))) :=
  pullback_preserves_smoothness_of_ideal (base_change_pullback_square p φ) E hE D hD

theorem base_change_preserves_property {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (morphism_evaluation_at_points : locally_generated_by_chart p Z E) :
    locally_generated_by_chart (pullback.snd p (Spec.map φ)) (Z.comap (pullback.fst p (Spec.map φ)))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) :=
  pullback_preserves_strong_generation (base_change_pullback_square p φ) Z E morphism_evaluation_at_points

end Chosen

end ideal_sheaf_smooth_resolution
