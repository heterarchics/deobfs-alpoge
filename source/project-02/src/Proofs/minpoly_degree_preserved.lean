import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



section section_name_14

open Polynomial IntermediateField Module

variable {F E Ω : Type*} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra E Ω] [Algebra F Ω]
  [IsScalarTower F E Ω]

theorem minpoly_degree_preserved_scheme_function_field_main_construction
    (hE : ∀ x : E, IsIntegral F x → x ∈ (algebraMap F E).range)
    {θ : Ω} (hθ : IsIntegral F θ) :
    (minpoly E θ).natDegree = (minpoly F θ).natDegree := by
  have hd := minpoly.dvd_map_of_isScalarTower F E θ
  have hg : (minpoly E θ).Monic := minpoly.monic hθ.tower_top
  have hl := integralClosure.mem_lifts_of_monic_of_dvd_map E (minpoly.monic hθ) hg hd
  obtain ⟨p, hp⟩ : ∃ p : F[X], p.map (algebraMap F E) = minpoly E θ := by
    rw [← mem_lifts, lifts_iff_coeff_lifts]
    rw [lifts_iff_coeff_lifts] at hl
    intro n
    obtain ⟨c, hc⟩ := hl n
    have hci : IsIntegral F ((minpoly E θ).coeff n) := by
      rw [← hc]; exact c.2
    obtain ⟨y, hy⟩ := RingHom.mem_range.mp (hE _ hci)
    exact ⟨y, hy⟩
  apply le_antisymm
  · exact (natDegree_le_of_dvd hd ((minpoly.monic hθ).map _).ne_zero).trans natDegree_map_le
  · have hp0 : p ≠ 0 := by
      rintro rfl
      rw [Polynomial.map_zero] at hp
      exact hg.ne_zero hp.symm
    have hdvd : minpoly F θ ∣ p := minpoly.dvd F θ (by
      rw [← aeval_map_algebraMap E, hp, minpoly.aeval])
    calc (minpoly F θ).natDegree ≤ p.natDegree := natDegree_le_of_dvd hdvd hp0
      _ = (minpoly E θ).natDegree := by rw [← hp, natDegree_map]

theorem adjoin_finite_rank_preserved [CharZero F]
    (hE : ∀ x : E, IsIntegral F x → x ∈ (algebraMap F E).range)
    {S : Set Ω} (hS : S.Finite) (hi : ∀ x ∈ S, IsIntegral F x) :
    finrank E (adjoin E S) = finrank F (adjoin F S) := by
  have : Finite S := hS.to_subtype
  have : FiniteDimensional F (adjoin F S) := finiteDimensional_adjoin hi
  obtain ⟨θ, h_embed_in_ring, hθ⟩ : ∃ θ ∈ adjoin F S, F⟮θ⟯ = adjoin F S := by
    obtain ⟨α, hα⟩ := Field.exists_primitive_element F (adjoin F S)
    exact ⟨α, α.2, by simpa only [lift_adjoin_simple, lift_top] using congr_arg lift hα⟩
  have theta_is_integral_2 : IsIntegral F θ :=
    (Algebra.IsIntegral.isIntegral (R := F) (⟨θ, h_embed_in_ring⟩ : adjoin F S)).map (adjoin F S).val
  have h_intro_103 : adjoin E S = E⟮θ⟯ := by
    apply le_antisymm
    · refine adjoin_le_iff.2 fun s hs => ?_
      have hs' : s ∈ F⟮θ⟯ := by rw [hθ]; exact subset_adjoin F S hs
      have hle : F⟮θ⟯ ≤ IntermediateField.restrictScalars F E⟮θ⟯ :=
        adjoin_simple_le_iff.2 (mem_adjoin_simple_self E θ)
      exact hle hs'
    · refine adjoin_simple_le_iff.2 ?_
      have hle : adjoin F S ≤ IntermediateField.restrictScalars F (adjoin E S) :=
        adjoin_le_iff.2 fun x hx => subset_adjoin E S hx
      exact hle h_embed_in_ring
  rw [h_intro_103, adjoin.finrank theta_is_integral_2.tower_top, minpoly_degree_preserved_scheme_function_field_main_construction hE theta_is_integral_2,
    ← adjoin.finrank theta_is_integral_2, hθ]

end section_name_14

theorem algebraic_element_adjoin_decomposition_implication : prop_implies_scheme_function_field_main_construction_7 := by
  intro _ K Ω _ _ _ _ M M' r b hle nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hb htop f hf
  letI : Algebra M M' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower M M' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : CharZero M := (algebraMap M Ω).charZero
  have hE : ∀ x : M', IsIntegral M x → x ∈ (algebraMap M M').range := by
    intro x hx
    have hx' : IsIntegral M (x : Ω) := hx.map (IsScalarTower.toAlgHom M M' Ω)
    exact RingHom.mem_range.mpr ⟨⟨x, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat x x.2 hx'.isAlgebraic⟩, rfl⟩
  have hS1 : (Set.range b).Finite := Set.finite_range b
  have hS2 : (insert f (Set.range b)).Finite := hS1.insert f
  have hi1 : ∀ x ∈ Set.range b, IsIntegral M x := by
    rintro _ ⟨i, rfl⟩; exact (hb i).isIntegral
  have norm_inv_two_i_complex_le_one : ∀ x ∈ insert f (Set.range b), IsIntegral M x := by
    rintro x (rfl | hx)
    · exact hf.isIntegral
    · exact hi1 x hx
  have h_preimage_top_2 : IntermediateField.adjoin M' (insert f (Set.range b)) = ⊤ :=
    eq_top_iff.2 (htop ▸ IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _))
  have hrank : Module.finrank M (IntermediateField.adjoin M (Set.range b)) =
      Module.finrank M (IntermediateField.adjoin M (insert f (Set.range b))) := by
    rw [← adjoin_finite_rank_preserved hE hS1 hi1,
      ← adjoin_finite_rank_preserved hE hS2 norm_inv_two_i_complex_le_one, htop, h_preimage_top_2]
  have : Finite (insert f (Set.range b) : Set Ω) := hS2.to_subtype
  have : FiniteDimensional M (IntermediateField.adjoin M (insert f (Set.range b))) :=
    IntermediateField.finiteDimensional_adjoin norm_inv_two_i_complex_le_one
  have heq := IntermediateField.eq_of_le_of_finrank_eq
    (IntermediateField.adjoin.mono M _ _ (Set.subset_insert f (Set.range b))) hrank
  have h_diff_det_2 : f ∈ IntermediateField.adjoin M (Set.range b) :=
    heq ▸ IntermediateField.subset_adjoin M _ (Set.mem_insert f _)
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup]
  exact h_diff_det_2

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
