module
public import Proofs.conditional_derivative_prop
public import Proofs.infinite_subgroup_polynomial
public import Proofs.height_place_comparison
public import Proofs.valuation_decomposition_conditions

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open NumberField Height Module MvPolynomial conditional_derivative_property nondegeneracy_and_valuation_extension

theorem conditional_derivative_property_holds : conditional_derivative_property := by
  intro main_bound_applied A B hoff g k _ _ θ r ι ι' _ _ ρ hρ ω G hω nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hsize F E _ _ _ _ _ _ _ _ σ hσ hcard total_coeff_degree z P hP h_stabilizer_comap
  classical
  have hz : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have := hP.system_aeval_vanishing hρ i
    rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at this
    exact (map_eq_zero_iff _ (algebraMap F E).injective).1 this
  obtain ⟨o, hΛ, ho⟩ := hP.representative_satisfies_nonvanishing_condition
  have h_cross_block : z o ≠ 0 := fun h => ho (by simp [h])
  have hint : has_empty_index ω.Λ z := ⟨o, hΛ, h_cross_block⟩
  set c := nonunit_coeff_extract σ with h_c_def_4
  have hc0 : ∀ s, c s ≠ 0 := fun s => Finsupp.mem_support_iff.1 (Finset.mem_filter.1 s.2.2).1
  have hc1 : ∀ s, c s ≠ 1 := fun s => (Finset.mem_filter.1 s.2.2).2
  set ω' := restrict_embedding_to_smaller_subalgebra (eqns_step_construction (poly_index_type σ) ω) (combined_field_map k σ) with h_omega_ge_half
  have hY : ∀ i, aeval (evaluate_point z c) (Sum.elim (eqns ρ) (combined_field_map k σ) i) = 0 := by
    rintro (i | p)
    · exact aeval_eqns_zero_under_transform hρ hz hc0 hc1 i
    · simp only [Sum.elim_inr]
      rw [aeval_eq_mul_aeval]
      have h := (hP.membership_iff_range_subset hσ).1 h_stabilizer_comap p.2
      rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at h
      rw [(map_eq_zero_iff _ (algebraMap F E).injective).1 h, mul_zero]
  have h_ratios : has_empty_index ω'.Λ (evaluate_point z c) := preserves_independent_set hint c
  by_cases hs : ω'.schneider_transcendence_height fun j => algebraMap F (AlgebraicClosure F) (evaluate_point z c j)
  · left
    set z' : Fin (r + 1) → AlgebraicClosure F := fun l => algebraMap F (AlgebraicClosure F) (z l)
    have hz' : ∀ i, aeval z' (ρ i) = 0 := fun i => by
      rw [show z' = algebraMap F (AlgebraicClosure F) ∘ z from rfl, aeval_algebraMap_apply]
      exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).2 (hz i)
    obtain ⟨P', hP'⟩ : ∃ P' : G.pointed_stalk_hom (AlgebraicClosure F), P'.compatibility_condition_extension_data_boundedness z' :=
      gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ hz' ⟨o, hΛ, (map_ne_zero _).2 h_cross_block⟩
    obtain ⟨H', h_subgroup_exists_2, h_subgroup_2⟩ := infinite_additive_subgroup_polynomial_condition main_bound_applied hρ G hω hσ hP' hs
    let f : AlgebraicClosure F →ₐ[F] E := (IsAlgClosure.equiv F (AlgebraicClosure F) E : _ →ₐ[F] E)
    let monotone_in_g_independence_valuation : AlgebraicClosure F →ₐ[k] E := f.restrictScalars k
    have hPf : G.map hρ monotone_in_g_independence_valuation P' = P := by
      refine gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext (G.base_change_map_ideal_hom_spec hρ monotone_in_g_independence_valuation hP') ?_
      convert hP using 2 with l
      simp [monotone_in_g_independence_valuation, f, z']
    refine ⟨H'.map (G.map hρ monotone_in_g_independence_valuation), ?_, fun b hb => ?_⟩
    · haveI := h_subgroup_exists_2
      exact Infinite.of_injective (AddSubgroup.equivMapOfInjective H' _ (G.map_injective_hahn_series_coefficients_and_embeddings hρ monotone_in_g_independence_valuation))
        (AddSubgroup.equivMapOfInjective H' _ (G.map_injective_hahn_series_coefficients_and_embeddings hρ monotone_in_g_independence_valuation)).injective
    · obtain ⟨b', hb', rfl⟩ := AddSubgroup.mem_map.1 hb
      rw [← hPf, ← map_add]
      have hQ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.representative_satisfies_representative_relation (P' + b')
      refine ((G.base_change_map_ideal_hom_spec hρ monotone_in_g_independence_valuation hQ).membership_iff_range_subset hσ).2 fun i => ?_
      have h0 := (hQ.membership_iff_range_subset hσ).1 (h_subgroup_2 b' hb') i
      have := congrArg f h0
      rw [map_zero, MvPolynomial.comp_aeval_apply] at this
      exact this
  · right
    have h1 := hoff (basis_count_formula g) k θ _ _ (Sum.elim (eqns ρ) (combined_field_map k σ))
      (property_closed_under_sum_elim (eqns_preserves_validity hρ) (preserves_under_valuation_decomposition_conditions hσ)) ω'
      (extend_preserves_nondegeneracy_and_valuation_extension_3 _ (preserve_under_construction_valuation_decomposition_conditions_2 hω)) (restrict_preserves_smooth_section _ (preserve_under_construction_valuation_decomposition_conditions_3 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat))
      (height_bound_with_polynomial_system hsize hcard total_coeff_degree) F (evaluate_point z c) hY h_ratios hs
    have h2 := logHeight_map_le z c
    have h3 := height_bound_under_map_valuation_decomposition_conditions ω ω' rfl z c hc0 hc1
    set d := finrank ℚ F
    set fs := basis_count_formula g
    set L := 1 + Real.log |(discr F : ℝ)|
    set H := ∑ i, ∑ α ∈ (σ i).support, logHeight₁ ((σ i).coeff α)
    have hsum : ∑ s, (3 * logHeight₁ (c s) + (d : ℝ) * Real.log 2) =
        3 * ∑ s, logHeight₁ (c s) + (Fintype.card (poly_index_type σ) : ℝ) * (d * Real.log 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : ∑ s, logHeight₁ (c s) ≤ H := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_le_sum fun i _ => ?_
      refine (Finset.sum_coe_sort _ (fun α => logHeight₁ ((σ i).coeff α))).le.trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => zero_le_logHeight₁ _
    have hHs : 0 ≤ ∑ s, logHeight₁ (c s) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have h5 : (Fintype.card (poly_index_type σ) : ℝ) ≤ fs := by exact_mod_cast card_index_type_bound hcard hsize.2.2.2.1 total_coeff_degree
    have fiber_count_indexed : 0 ≤ ω.restricted_log_height_good_points_derivations z := finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
    have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have linear_le_tower : Real.log 2 ≤ L := by have := Real.log_two_lt_d9; linarith
    have ha : (0 : ℝ) ≤ A fs := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ B fs d := Nat.cast_nonneg _
    have e1 : (Fintype.card (poly_index_type σ) : ℝ) * (d * Real.log 2) ≤ fs * d * L := by
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      have h_last_bound : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      rw [mul_assoc]
      exact mul_le_mul h5 (mul_le_mul_of_nonneg_left linear_le_tower hd) (mul_nonneg hd h_last_bound) (Nat.cast_nonneg _)
    have e2 := mul_le_mul_of_nonneg_left h3 ha
    have eval_one_neg_three_sum_twelve := mul_le_mul_of_nonneg_left e1 ha
    have eval_one_plus_three_sum_twelve := mul_le_mul_of_nonneg_left h4 ha
    have eval_zero_neg_poly_eq_t_minus_three_sq := mul_nonneg ha fiber_count_indexed
    show logHeight z ≤ ((3 * A fs : ℕ) : ℝ) * (ω.restricted_log_height_good_points_derivations z + H) + ((B fs d + A fs * fs * d : ℕ) : ℝ) * L
    push_cast
    rw [hsum] at e2
    linear_combination h2 + h1 + e2 + eval_one_neg_three_sum_twelve + 3 * eval_one_plus_three_sum_twelve + 2 * eval_zero_neg_poly_eq_t_minus_three_sq

end valuation_height_bounds_3.derivation_height_main
