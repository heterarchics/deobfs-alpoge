import Mathlib
import Background.ideal_sheaf_lifting
import Background.difference_ideal_sheaf
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_subscheme
import Background.saturation_ideal_localization
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_pullback
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem ker_le_of_factor {A B T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T) (e : A ⟶ B)
    (h : e ≫ g = f) : g.ker ≤ f.ker := by
  subst h
  exact Scheme.Hom.le_ker_comp e g

theorem comap_isomorphism_compat {X X₁ X₁' : Scheme.{u}} (π : X₁ ⟶ X)
    (f : X₁' ≅ X₁) (Z D : X.IdealSheafData) (h_freeness_condition : locally_principal_ideal (Z.comap π))
    [QuasiCompact (complement_support_inclusion_morphism π Z D)]
    [QuasiCompact (complement_support_inclusion_morphism (f.hom ≫ π) Z D)] :
    (ideal_sheaf_data_ker_of_morphism π Z D).comap f.hom = ideal_sheaf_data_ker_of_morphism (f.hom ≫ π) Z D := by
  have h_algebra_map_eq_3 : ideal_sheaf_data_ker_of_morphism (f.hom ≫ π) Z D
      = ideal_sheaf_data_ker_of_morphism f.hom (Z.comap π) (D.comap π) :=
    pushforward_ideal_sheaf_congr (f.hom ≫ π) f.hom Z D (Z.comap π) (D.comap π)
      (by rw [Scheme.IdealSheafData.comap_comp])
      (by rw [Scheme.IdealSheafData.comap_comp])
  obtain ⟨m₀, hiso, hm₀⟩ :=
    Scheme.IdealSheafData.iso_induced_subscheme_iso f.hom (D.comap π)
  have := hiso
  have hsupp : ((Z.comap π).comap f.hom).support.compl
      = f.hom ⁻¹ᵁ (Z.comap π).support.compl := by
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  have h1 : m₀ ⁻¹ᵁ complement_support_open_in_subscheme π Z D
      = ((D.comap π).comap f.hom).subschemeι ⁻¹ᵁ (f.hom ⁻¹ᵁ (Z.comap π).support.compl) :=
    congrArg (fun w => w ⁻¹ᵁ (Z.comap π).support.compl) hm₀
  have hV' : complement_support_open_in_subscheme f.hom (Z.comap π) (D.comap π)
      = m₀ ⁻¹ᵁ complement_support_open_in_subscheme π Z D := by
    rw [h1]
    exact congrArg (fun W => ((D.comap π).comap f.hom).subschemeι ⁻¹ᵁ W) hsupp
  have m_factors_through : m₀ ≫ ((D.comap π).subschemeι ≫ inv f.hom)
      = ((D.comap π).comap f.hom).subschemeι := by
    rw [← Category.assoc, hm₀, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have h_inv_m0_comap : inv m₀ ≫ ((D.comap π).comap f.hom).subschemeι
      = (D.comap π).subschemeι ≫ inv f.hom := by
    rw [IsIso.inv_comp_eq, m_factors_through]
  have h_complement_open_2 : complement_support_open_in_subscheme π Z D
      ≤ inv m₀ ⁻¹ᵁ complement_support_open_in_subscheme f.hom (Z.comap π) (D.comap π) := by
    rw [hV']
    have h3 : inv m₀ ⁻¹ᵁ (m₀ ⁻¹ᵁ complement_support_open_in_subscheme π Z D)
        = (inv m₀ ≫ m₀) ⁻¹ᵁ complement_support_open_in_subscheme π Z D := rfl
    rw [h3, IsIso.inv_hom_id]
    simp
  have h_factorization_10 : (Scheme.Hom.resLE m₀ (complement_support_open_in_subscheme π Z D)
        (complement_support_open_in_subscheme f.hom (Z.comap π) (D.comap π)) (le_of_eq hV'))
      ≫ (complement_support_inclusion_morphism π Z D ≫ inv f.hom)
      = complement_support_inclusion_morphism f.hom (Z.comap π) (D.comap π) := by
    rw [complement_support_inclusion_unfold π Z D,
      complement_support_inclusion_unfold f.hom (Z.comap π) (D.comap π),
      ← Category.assoc, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      Category.assoc, m_factors_through]
  have h_forall_y_in_s1 : (Scheme.Hom.resLE (inv m₀)
        (complement_support_open_in_subscheme f.hom (Z.comap π) (D.comap π))
        (complement_support_open_in_subscheme π Z D) h_complement_open_2)
      ≫ complement_support_inclusion_morphism f.hom (Z.comap π) (D.comap π)
      = complement_support_inclusion_morphism π Z D ≫ inv f.hom := by
    rw [complement_support_inclusion_unfold f.hom (Z.comap π) (D.comap π),
      complement_support_inclusion_unfold π Z D, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
      Category.assoc, h_inv_m0_comap, Category.assoc]
  have hcomp : (complement_support_inclusion_morphism π Z D ≫ inv f.hom) ≫ f.hom
      = complement_support_inclusion_morphism π Z D := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have : QuasiCompact (complement_support_inclusion_morphism π Z D ≫ inv f.hom) := inferInstance
  have : QuasiCompact ((complement_support_inclusion_morphism π Z D ≫ inv f.hom) ≫ f.hom) := by
    rw [hcomp]
    infer_instance
  have hL := ker_comap_of_open_immersion
    (complement_support_inclusion_morphism π Z D ≫ inv f.hom) f.hom
  rw [hcomp] at hL
  rw [h_algebra_map_eq_3, ideal_sheaf_map_eq_ker_ideal_sheaf_smooth_resolution π Z D, hL,
    ideal_sheaf_map_eq_ker_ideal_sheaf_smooth_resolution f.hom (Z.comap π) (D.comap π)]
  exact le_antisymm (ker_le_of_factor _ _ _ h_factorization_10) (ker_le_of_factor _ _ _ h_forall_y_in_s1)

theorem closed_immersion_factorization_through {X X₁ S S₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (existence_of_differentiable_determinant_function : Scheme.Hom.ker ι₁ = ideal_sheaf_data_ker_of_morphism π Z (Scheme.Hom.ker ι)) :
    ∃ (e : S ≅ (Scheme.Hom.ker ι).subscheme)
      (e₁ : S₁ ≅ (ideal_sheaf_data_ker_of_morphism π Z (Scheme.Hom.ker ι)).subscheme),
      e.hom ≫ (Scheme.Hom.ker ι).subschemeι = ι ∧
        e₁.hom ≫ (ideal_sheaf_data_ker_of_morphism π Z (Scheme.Hom.ker ι)).subschemeι = ι₁ ∧
        e₁.hom ≫ ideal_subscheme_lift π Z (Scheme.Hom.ker ι) = ρ ≫ e.hom := by
  have scaled_k_pow8_eq : (Scheme.Hom.ker ι).subschemeι.ker = Scheme.Hom.ker ι :=
    Scheme.IdealSheafData.ker_subschemeι _
  have h_length_bound_5 : (ideal_sheaf_data_ker_of_morphism π Z (Scheme.Hom.ker ι)).subschemeι.ker
      = ideal_sheaf_data_ker_of_morphism π Z (Scheme.Hom.ker ι) :=
    Scheme.IdealSheafData.ker_subschemeι _
  have hu : IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq scaled_k_pow8_eq) ≫
      (Scheme.Hom.ker ι).subschemeι = ι := IsClosedImmersion.lift_fac _ _ _
  have : IsIso (IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq scaled_k_pow8_eq)) :=
    IsClosedImmersion.isIso_of_ker_eq ι (Scheme.Hom.ker ι).subschemeι _ hu scaled_k_pow8_eq.symm
  have hu₁ : IsClosedImmersion.lift (ideal_sheaf_data_ker_of_morphism π Z (Scheme.Hom.ker ι)).subschemeι ι₁
        (le_of_eq (h_length_bound_5.trans existence_of_differentiable_determinant_function.symm)) ≫
      (ideal_sheaf_data_ker_of_morphism π Z (Scheme.Hom.ker ι)).subschemeι = ι₁ :=
    IsClosedImmersion.lift_fac _ _ _
  have : IsIso (IsClosedImmersion.lift (ideal_sheaf_data_ker_of_morphism π Z (Scheme.Hom.ker ι)).subschemeι ι₁
      (le_of_eq (h_length_bound_5.trans existence_of_differentiable_determinant_function.symm))) :=
    IsClosedImmersion.isIso_of_ker_eq ι₁ (ideal_sheaf_data_ker_of_morphism π Z (Scheme.Hom.ker ι)).subschemeι _
      hu₁ (existence_of_differentiable_determinant_function.trans h_length_bound_5.symm)
  refine ⟨asIso (IsClosedImmersion.lift (Scheme.Hom.ker ι).subschemeι ι (le_of_eq scaled_k_pow8_eq)),
    asIso (IsClosedImmersion.lift (ideal_sheaf_data_ker_of_morphism π Z (Scheme.Hom.ker ι)).subschemeι ι₁
      (le_of_eq (h_length_bound_5.trans existence_of_differentiable_determinant_function.symm))), hu, hu₁, ?_⟩
  rw [← cancel_mono (Scheme.Hom.ker ι).subschemeι, Category.assoc,
    ideal_subscheme_lift_commutes π Z (Scheme.Hom.ker ι), ← Category.assoc]
  simp only [asIso_hom]
  rw [hu₁, Category.assoc, hu, hsq]

theorem comap_closed_immersion_ideal_sheaf_smooth_resolution_2 {X X₁ S S₁ : Scheme.{u}}
    {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [IsLocallyNoetherian X₁] [IsLocallyNoetherian S₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (existence_of_differentiable_determinant_function : Scheme.Hom.ker ι₁ = ideal_sheaf_data_ker_of_morphism π Z (Scheme.Hom.ker ι))
    (E : List X.IdealSheafData)
    (h_regular_embedding_2 : locally_generated_by_chart p Z (Scheme.Hom.ker ι :: E))
    (h_intro_var_35 : Scheme.Hom.ker ι ≤ Z) (hπ : normalized_blowup π Z)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    (ideal_sheaf_data_ker_of_morphism π Z D).comap ι₁ =
      ideal_sheaf_data_ker_of_morphism ρ (Z.comap ι) (D.comap ι) := by
  obtain ⟨e, e₁, he, he₁, hcomm⟩ :=
    closed_immersion_factorization_through π Z ι ι₁ ρ hsq existence_of_differentiable_determinant_function
  have : IsLocallyNoetherian (ideal_sheaf_data_ker_of_morphism π Z (Scheme.Hom.ker ι)).subscheme :=
    subscheme_locally_noetherian _
  have hq := ideal_lift_preserves_quasi_finite π Z (Scheme.Hom.ker ι) hπ
  have h_aux_7 : (e₁.hom ≫ ideal_subscheme_lift π Z (Scheme.Hom.ker ι)) ≫
      (Scheme.Hom.ker ι).subschemeι = ρ ≫ ι := by
    rw [Category.assoc, ideal_subscheme_lift_commutes, ← Category.assoc, he₁, hsq]
  have log_bound_2 := blowup_comap_via_canonical_morphism p π Z (Scheme.Hom.ker ι) E h_regular_embedding_2 h_intro_var_35 hπ D hD
  have h1 : (ideal_sheaf_data_ker_of_morphism π Z D).comap ι₁
      = ((ideal_sheaf_data_ker_of_morphism π Z D).comap
          (ideal_sheaf_data_ker_of_morphism π Z (Scheme.Hom.ker ι)).subschemeι).comap e₁.hom := by
    rw [← he₁, Scheme.IdealSheafData.comap_comp]
  rw [h1, log_bound_2, comap_isomorphism_compat
    (ideal_subscheme_lift π Z (Scheme.Hom.ker ι)) e₁ (Z.comap (Scheme.Hom.ker ι).subschemeι)
    (D.comap (Scheme.Hom.ker ι).subschemeι) hq.1]
  refine pushforward_ideal_sheaf_congr _ ρ _ _ _ _ ?_ ?_
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h_aux_7]
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h_aux_7]

theorem comap_closed_immersion_ideal_sheaf_smooth_resolution_3 {X X₁ S S₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S) (hsq : ι₁ ≫ π = ρ ≫ ι)
    (Z : X.IdealSheafData) :
    (ideal_sheaf_data_comap π Z).comap ι₁ = ideal_sheaf_data_comap ρ (Z.comap ι) := by
  rw [ideal_sheaf_data_comap_eq, ideal_sheaf_data_comap_eq, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hsq]

theorem list_comap_closed_immersion {X X₁ S S₁ : Scheme.{u}}
    {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (ι : S ⟶ X) (ι₁ : S₁ ⟶ X₁) (ρ : S₁ ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [IsLocallyNoetherian X₁] [IsLocallyNoetherian S₁]
    (hsq : ι₁ ≫ π = ρ ≫ ι)
    (existence_of_differentiable_determinant_function : Scheme.Hom.ker ι₁ = ideal_sheaf_data_ker_of_morphism π Z (Scheme.Hom.ker ι))
    (E : List X.IdealSheafData)
    (h_regular_embedding_2 : locally_generated_by_chart p Z (Scheme.Hom.ker ι :: E))
    (h_intro_var_35 : Scheme.Hom.ker ι ≤ Z) (hπ : normalized_blowup π Z) :
    (List.map (ideal_sheaf_data_ker_of_morphism π Z) E ++ [ideal_sheaf_data_comap π Z]).map
        (fun A => A.comap ι₁) =
      List.map (ideal_sheaf_data_ker_of_morphism ρ (Z.comap ι)) (List.map (fun D => D.comap ι) E) ++
        [ideal_sheaf_data_comap ρ (Z.comap ι)] := by
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine List.map_congr_left ?_
    intro D hD
    exact comap_closed_immersion_ideal_sheaf_smooth_resolution_2 p π Z ι ι₁ ρ hsq existence_of_differentiable_determinant_function E h_regular_embedding_2 h_intro_var_35 hπ D hD
  · rw [comap_closed_immersion_ideal_sheaf_smooth_resolution_3 π ι ι₁ ρ hsq Z]

end ideal_sheaf_smooth_resolution

end
