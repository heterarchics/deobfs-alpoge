import Proofs.witt_vector_approximation
import Proofs.height_poly_evaluation_bound
import Proofs.degree_monotone_power_bound
import Proofs.specialize_map_norm_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework bounded_height_framework.V entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module _root_.diophantine_approximation_height_bounds
  Height bounded_height_framework.V.algebraic_independence_bounding
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)

theorem main_result_20 : unit_equation_solvability := by
  intro a G G' hS polynomial_bound_implies_main merge constraint_poly_hensel_lift_transcendence input h_input quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d sz Q δ C0 r
    hW hn witness_x h_coeff h_bound_39 hsize hcover h_delta_g_le strong_kernel_prop h_con_seq
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have denominator := approximation_teichmuller.number_field_p_adic_transfer.denominator_clearing_existence_height_function_properties_3
  have f_is_additive := approximation_teichmuller.number_field_p_adic_transfer.height_function_properties_holds_height_function_properties
  have h_one_le_sz : 1 ≤ sz := Nat.one_le_iff_ne_zero.mpr fun h => by
    rw [h, Nat.cast_zero, zero_mul] at h_delta_g_le; linarith
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have card_gamma_le_sz : card γ ≤ sz := by omega
  obtain ⟨property_B_monotone_in_R, hsa⟩ : ∃ property_B_monotone_in_R : ℕ, property_B_monotone_in_R = sz + a := ⟨_, rfl⟩
  have h_sz_le_mono_bound : sz ≤ property_B_monotone_in_R := by omega
  have h_card_le_bound : card γ ≤ property_B_monotone_in_R := by omega
  have h_card_bound_13 : card (σ ⊕ ν) ≤ property_B_monotone_in_R := by rw [Fintype.card_sum]; omega
  obtain ⟨shift_preserves_span_pair, h_bound_instance⟩ : ∃ shift_preserves_span_pair : ℕ, shift_preserves_span_pair = sz + n * k := ⟨_, rfl⟩
  obtain ⟨den, cof, num, h_denom, h_product_bound, hnum, hpres⟩ :=
    constraint_poly_hensel_lift_transcendence γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e shift_preserves_span_pair hW (by omega) (fast_growing_pred_monotone hcover (by omega))
  obtain ⟨h_nat_sum_eq, h_sum_bound_4⟩ : ∃ h_nat_sum_eq : ℕ, h_nat_sum_eq = G shift_preserves_span_pair + property_B_monotone_in_R := ⟨_, rfl⟩
  obtain ⟨Hc, h_continuous_on⟩ : ∃ Hc : ℕ, Hc = witt_vector_height_assembly.witt_vector_poly_eval.bounded_model_framework.height_ratio_coefficient G property_B_monotone_in_R := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℕ, g1 = Hc + property_B_monotone_in_R + n * k := ⟨_, rfl⟩
  obtain ⟨is_norm_on_R2, seminorm_bound, mem_adjoin_inverse_eval⟩ :=
    merge ζ φ d (n * k) g1 (Hc : ℝ) (by omega) (by exact_mod_cast (by omega : Hc ≤ g1))
  obtain ⟨km, final_assembly_result⟩ : ∃ km : ℕ, km = G h_nat_sum_eq + is_norm_on_R2 + 2 * d * property_B_monotone_in_R * property_B_monotone_in_R + d * property_B_monotone_in_R + 2 * property_B_monotone_in_R + k + 1 :=
    ⟨_, rfl⟩
  have h_alg_map_mem : G h_nat_sum_eq ≤ km := by omega
  have degree_le_x : k + 1 ≤ km := by omega
  have km_pos : 0 < km := by omega
  have transition_bound : (is_norm_on_R2 : ℝ) ≤ km := by exact_mod_cast (show is_norm_on_R2 ≤ km by omega)
  have h_det_ne_zero : 2 * d * Fintype.card (σ ⊕ ν) * (sz : ℝ) ≤ km := by
    have h1 : 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ 2 * d * property_B_monotone_in_R * property_B_monotone_in_R :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h_card_bound_13) h_sz_le_mono_bound
    exact_mod_cast (show 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ km by omega)
  have card_plus_two_le_km : (d : ℝ) * Fintype.card γ ≤ km := by
    have h1 : d * Fintype.card γ ≤ d * property_B_monotone_in_R := Nat.mul_le_mul_left _ h_card_le_bound
    exact_mod_cast (show d * Fintype.card γ ≤ km by omega)
  have h_km_pos : (0 : ℝ) < km := by exact_mod_cast km_pos
  have h_inv_km_le : 1 / (km : ℝ) ≤ δ / 2 := by
    have h1 : (2 * sz : ℝ) ≤ km := by exact_mod_cast (show 2 * sz ≤ km by omega)
    rw [div_le_div_iff₀ h_km_pos two_pos]
    nlinarith [mul_le_mul_of_nonneg_right h1 hδ.le]
  obtain ⟨eta2_over_eta3_cubed, hg3⟩ : ∃ eta2_over_eta3_cubed : ℕ, eta2_over_eta3_cubed = km + G shift_preserves_span_pair + 8 * (property_B_monotone_in_R * property_B_monotone_in_R) + 8 * property_B_monotone_in_R + 8 := ⟨_, rfl⟩
  have h_card_sum_2 : n + km + d + e + card (Option γ) + card (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type (σ ⊕ ν) φ) + card
      (approximation_teichmuller.number_field_p_adic_transfer.numerator_index_type_height_function_properties ζ φ) +
      card (Option σ) ≤ eta2_over_eta3_cubed := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    have h2 : card φ * (2 * card ζ) ≤ 2 * (property_B_monotone_in_R * property_B_monotone_in_R) := by
      have := Nat.mul_le_mul (show card φ ≤ property_B_monotone_in_R by omega) (show card ζ ≤ property_B_monotone_in_R by omega)
      calc card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
        _ ≤ 2 * (property_B_monotone_in_R * property_B_monotone_in_R) := by omega
    omega
  have sigma_threshold : card (Option σ) + d ≤ a := by rw [Fintype.card_option]; omega
  obtain ⟨h_main_result_4, h_product_lower_bound, h_polynomial_bound⟩ := polynomial_bound_implies_main (Option γ) (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type (σ ⊕ ν) φ)
      (approximation_teichmuller.number_field_p_adic_transfer.numerator_index_type_height_function_properties ζ φ) (Option σ) den
    num approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.witt_index_singleton (.inr (.inr 0)) n km d e eta2_over_eta3_cubed Q r sigma_threshold hn km_pos h_card_sum_2
    (height_bound_monotonicity_resultant_height_bounds_2 h_denom (by omega)) (fun l => height_bound_monotonicity_resultant_height_bounds_2 (hnum l) (by omega)) h_con_seq
  have hE := g_prime_lower_bound hS (h_left_kernel := card γ) (show n ≤ a by omega) (show d ≤ a by omega)
    (show k ≤ sz by omega) card_gamma_le_sz hsa h_bound_instance h_continuous_on hg1 seminorm_bound h_sum_bound_4 final_assembly_result hg3
  have h_bound_ge : (Q + 2) ^ G eta2_over_eta3_cubed * (2 * d * card γ + 1) * ((2 * (d + 1) * is_norm_on_R2 + 1) * sz) ≤
      (Q + 2) ^ G' sz := by
    rw [mul_assoc]; exact exponential_power_bound_witt_vector_approximation_2 hE
  have one_le_power_times : 1 ≤ (((Q + 2) ^ G eta2_over_eta3_cubed : ℕ) : ℝ) * h_main_result_4 := by push_cast; exact h_product_lower_bound
  obtain ⟨product_triple_homomorphism, h_prop_2, h_pos_4, h_product_le_one, hom_bound, h_card_product_bound, h_delta_le_rho_delta⟩ :=
    existence_small_real_multiplier (Nat.one_le_pow _ _ (by omega)) h_one_le_sz h_delta_g_le one_le_power_times h_bound_ge
  refine ⟨product_triple_homomorphism, by push_cast at h_prop_2; exact h_prop_2, ?_⟩
  intro F _ _ hd J c t ϑ pa pb hdisc hI hc h_norm_sq_nonneg h_threshold_pos hD bounded_integral_power_and_root hβ hfin hinf horder
  have ball_weighted_finsupp : discr_log_bound_height_bound_monomial_system F ≤ product_triple_homomorphism * J := hdisc
  have h_discr_bound : 1 ≤ discr_log_bound_height_bound_monomial_system F := (f_is_additive F).1
  have j_squared_eq_neg_one : 0 < J := pos_of_mul_pos_right (by linarith) h_pos_4.le
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left j_squared_eq_neg_one.le h_product_le_one
    linarith
  have h_discr_log_le_j : discr_log_bound_height_bound_monomial_system F ≤ J := ball_weighted_finsupp.trans (mul_le_of_le_one_left j_squared_eq_neg_one.le h_product_le_one)
  have log_house_nonneg_3 : ∀ x : 𝓞 F, 0 ≤ log_house x := fun x => ((f_is_additive F).2 x 0).2.2.2.1
  have h_log_house_eq : ∀ m : ℤ, log_house (m : 𝓞 F) = bounded_height_framework.negation_vector m := fun m => ((f_is_additive F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have h_nonneg_prod : C0 * J ≤ sz * J := mul_le_mul_of_nonneg_right strong_kernel_prop j_squared_eq_neg_one.le
  have h_sz_j_le_bound : (sz : ℝ) * J ≤ property_B_monotone_in_R * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h_sz_le_mono_bound) j_squared_eq_neg_one.le
  have h_extra_2 : ∀ j, ht (c j) ≤ J := fun j => (hc j).trans (mul_le_of_le_one_left j_squared_eq_neg_one.le h_product_le_one)
  have htJ : ∀ l, ht (t l) ≤ sz * J := fun l => (h_norm_sq_nonneg l).trans h_nonneg_prod
  have ht_le_sz_mul_j : ht ϑ ≤ sz * J := h_threshold_pos.trans h_nonneg_prod
  have hquot : ∀ P, bounded_univariate_poly_of_mv sz P → ht (polynomial_eval_via_hom c t ϑ P / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D) ≤ Hc
      * J :=
    fun P hP => h_continuous_on ▸ witt_vector_height_assembly.witt_vector_poly_eval.bounded_model_framework.height_of_ratio_bound quot
        (height_bound_monotonicity_resultant_height_bounds_2 hcover.1 h_sz_le_mono_bound)
      (poly_height_le_mono hP h_sz_le_mono_bound) h_card_le_bound h_card_bound_13 c t ϑ J hJ1 h_extra_2 (fun l => (htJ l).trans h_sz_j_le_bound)
      (ht_le_sz_mul_j.trans h_sz_j_le_bound)
  have hz : ∀ f i, ht (polynomial_eval_via_hom c t ϑ (𝒜.z f i) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D) ≤ Hc * J :=
    fun f i => hquot _ (hcover.2.2.1 f i)
  have h_bound_19 : ∀ f, polynomial_eval_via_hom c t ϑ (𝒜.β f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D ≠ 0 ∧
      ht (polynomial_eval_via_hom c t ϑ (𝒜.β f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D) ≤ Hc * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, hquot _ (hcover.2.2.2 f)⟩
  obtain ⟨star_direction_dichotomy, point_y_coordinate, denominator_bound_2, denominator_bound, hyc⟩ := denominator F γ c
  obtain ⟨analytic_polynomial_approximation, opaque_satisfies_relation_at_tau, h_denominator_rel, h_denominator_prop, specialization_transfer_preservation_polynomial_evaluation_and_n⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (product_triple_homomorphism * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, product_triple_homomorphism * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, (sz : ℝ) * J :=
        Finset.sum_le_sum fun l _ => (h_norm_sq_nonneg l).trans h_nonneg_prod
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_log_bound_11 : Real.log star_direction_dichotomy ≤ d * (Fintype.card γ * (product_triple_homomorphism * J)) := by
    rw [← hdR]; exact denominator_bound.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have mem_hypothesis : ∀ g, log_house (point_y_coordinate g) ≤ 2 * d * (Fintype.card γ * (product_triple_homomorphism * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have log_prime_ideal_bound : Real.log analytic_polynomial_approximation ≤ d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by
    rw [← hdR]; exact h_denominator_prop.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have h_log_house_bound_13 : ∀ l, log_house (opaque_satisfies_relation_at_tau l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := fun l => by
    rw [← hdR]; exact (specialization_transfer_preservation_polynomial_evaluation_and_n l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have log_house_eq_log : log_house (star_direction_dichotomy : 𝓞 F) = Real.log star_direction_dichotomy := by
    rw [← approximation_teichmuller.number_field_p_adic_transfer.log_abs_nat_eq_log denominator_bound_2, ← h_log_house_eq]; norm_cast
  have log_house_eq : log_house (analytic_polynomial_approximation : 𝓞 F) = Real.log analytic_polynomial_approximation := by
    rw [← approximation_teichmuller.number_field_p_adic_transfer.log_abs_nat_eq_log h_denominator_rel, ← h_log_house_eq]; norm_cast
  have h_card_bound_11 : 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right h_det_ne_zero j_squared_eq_neg_one.le
    linarith
  obtain ⟨nn, ww, indexed_scalar_family, gg, U, M, μ, h_main_3, obtain_second_component, norm_sq_bound, hyg, h_7, fiber_product, h_bound_24, obtain_witness_2, omega1_relation, h_last_6, obtain_component, hS0, fiber_product_construction,
    hnorm⟩ :=
    mem_adjoin_inverse_eval F hd J (fun f i => polynomial_eval_via_hom c t ϑ (𝒜.z f i) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D)
      (fun f => polynomial_eval_via_hom c t ϑ (𝒜.β f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D) pa pb h_discr_log_le_j hz h_bound_19
          hfin hinf
  obtain ⟨pair_zero_eq_encode_decode_state, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h_nonneg_4 : 0 ≤ h_main_3 := (log_house_nonneg_3 _).trans (norm_sq_bound pair_zero_eq_encode_decode_state true).2.1
  have h_sum_nonneg : 0 ≤ obtain_second_component := (log_house_nonneg_3 _).trans (hyg pair_zero_eq_encode_decode_state).1
  let x : approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (analytic_polynomial_approximation : 𝓞 F) opaque_satisfies_relation_at_tau)
    (Sum.elim
      (fun q => if q.2 = 2 then indexed_scalar_family q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : approximation_teichmuller.number_field_p_adic_transfer.numerator_index_type_height_function_properties ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let off_diagonal_block : approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type (σ ⊕ ν) φ ⊕ approximation_teichmuller.number_field_p_adic_transfer.numerator_index_type_height_function_properties ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (star_direction_dichotomy : 𝓞 F) point_y_coordinate
  let τ : approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type (σ ⊕ ν) φ ⊕ approximation_teichmuller.number_field_p_adic_transfer.numerator_index_type_height_function_properties ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then obtain_second_component / J else if q.2 = 3 then (km : ℝ) else h_main_3 / J)
        (fun j => if j = 0 then (km : ℝ) else log_house M / J)))
    (fun o => o.elim (km : ℝ) fun _ => h_main_3 / J)
  have hxd : ∀ f s, x (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f s) = nn f s :=
      by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = indexed_scalar_family f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      change algebraMap (𝓞 F) F (point_y_coordinate g) = algebraMap (𝓞 F) F (star_direction_dichotomy : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      change algebraMap (𝓞 F) F (opaque_satisfies_relation_at_tau l) = algebraMap (𝓞 F) F (analytic_polynomial_approximation : 𝓞 F) * t l
      rw [map_natCast]; exact (specialization_transfer_preservation_polynomial_evaluation_and_n l).1) bounded_integral_power_and_root
  dsimp only at hP
  obtain ⟨h_first_component, -, h_p_witness⟩ := hP
  have h_tau_2 :=
      fun j s => approximation_teichmuller.number_field_p_adic_transfer.quadratic_form_expansion_height_function_properties (n * k) (fun v => algebraMap (𝓞 F) F (x v))
          (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D)
    (fun f => polynomial_eval_via_hom c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f true)) ^ (n * k) /
        (polynomial_eval_via_hom c t ϑ (𝒜.β f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D) =
      ∑ f, (indexed_scalar_family f : F) * nn f true ^ (n * k) / (polynomial_eval_via_hom c t ϑ (𝒜.β f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t
          𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have det_diophantine : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f false)) ^ (n * k) /
        (polynomial_eval_via_hom c t ϑ (𝒜.β f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (polynomial_eval_via_hom c t ϑ (𝒜.β f) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c
          t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have H_product_rule : ∏ f, polynomial_eval_via_hom c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      fun f _ => hβ f
  have kernel_nonzero : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_first_component.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (kernel_nonzero (Nat.cast_ne_zero.mpr denominator_bound_2.ne'))
    · exact isUnit_iff_ne_zero.mpr (kernel_nonzero (Nat.cast_ne_zero.mpr h_denominator_rel.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (kernel_nonzero (norm_sq_bound f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (kernel_nonzero h_bound_24)
      · exact isUnit_iff_ne_zero.mpr (kernel_nonzero omega1_relation)
    · rw [h_tau_2, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero H_product_rule hS0)
  have hden : algebraMap (𝓞 F) F (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x den) =
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    approximation_teichmuller.number_field_p_adic_transfer.mv_poly_eval_commutes_with_algebra_map _ _ _
  have hrel := (h_p_witness hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (polynomial_eval_via_hom c t ϑ (𝒜.z f i) / mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c t 𝒜.D) := ((norm_sq_bound f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_tau_2, h_tau_2, hS, det_diophantine]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, polynomial_eval_via_hom c t ϑ (𝒜.β f)) * fiber_product_construction⟩
  have h_seminorm_le : (is_norm_on_R2 : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right transition_bound j_squared_eq_neg_one.le
  have h_extra_2 : 2 * ((d : ℝ) * (Fintype.card γ * (product_triple_homomorphism * J))) ≤ h_main_result_4 * J := by
    have := mul_le_mul_of_nonneg_right h_card_product_bound j_squared_eq_neg_one.le
    linear_combination this
  have h_nonneg_product_6 : 0 ≤ (d : ℝ) * (Fintype.card γ * (product_triple_homomorphism * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by positivity
  have existence_special_eigenvector : approximation_teichmuller.number_field_p_adic_transfer.number_field_solution_data den num km h_main_result_4 J c' off_diagonal_block τ (star_direction_dichotomy : ℤ) := by
    refine ⟨ball_weighted_finsupp.trans (mul_le_mul_of_nonneg_right ?_ j_squared_eq_neg_one.le), ?_, ?_, ?_, ?_, ?_⟩
    · exact hom_bound
    · intro o
      cases o with
      | none =>
        change log_house (star_direction_dichotomy : 𝓞 F) ≤ h_main_result_4 * J
        rw [log_house_eq_log]
        linear_combination h_log_bound_11 + h_nonneg_product_6 + h_extra_2
      | some g =>
        change log_house (point_y_coordinate g) ≤ h_main_result_4 * J
        linear_combination mem_hypothesis g + h_extra_2
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change log_house (analytic_polynomial_approximation : 𝓞 F) ≤ km * J
          rw [log_house_eq]
          linear_combination log_prime_ideal_bound + hpost + h_card_bound_11
        | some l =>
          exact ⟨(h_log_house_bound_13 l).trans h_card_bound_11, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change log_house (nn f false) ≤ h_main_3 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (norm_sq_bound f false).2.1
          · change h_main_3 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_7.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · change log_house (nn f true) ≤ h_main_3 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (norm_sq_bound f true).2.1
          · change h_main_3 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_7.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · change log_house (indexed_scalar_family f) ≤ obtain_second_component / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (hyg f).1
          · change obtain_second_component / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact fiber_product.trans h_seminorm_le
        · refine ⟨?_, le_rfl⟩
          change log_house (gg f) ≤ km * J
          exact (hyg f).2.trans h_seminorm_le
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change log_house U ≤ km * J
          exact obtain_witness_2.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · change log_house M ≤ log_house M / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']
          · change log_house M / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]
            exact (h_last_6.trans (mul_le_mul_of_nonneg_left h_discr_log_le_j (Nat.cast_nonneg is_norm_on_R2))).trans h_seminorm_le
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change log_house μ ≤ km * J
          exact obtain_component.trans h_seminorm_le
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change log_house (ww f s i) ≤ h_main_3 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact ((norm_sq_bound f s).2.2 i).2
          · change h_main_3 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_7.trans h_seminorm_le
    · intro h0
      have k_nonneg : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, k_nonneg, map_zero])
    · intro l
      change mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x den * w' l = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c' x (num l)
      apply inj
      rw [map_mul, hden, approximation_teichmuller.number_field_p_adic_transfer.mv_poly_eval_commutes_with_algebra_map]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr denominator_bound_2.ne', ?_⟩
      rw [approximation_teichmuller.number_field_p_adic_transfer.log_abs_nat_eq_log denominator_bound_2]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left j_squared_eq_neg_one.le h_product_le_one)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right card_plus_two_le_km j_squared_eq_neg_one.le
      linear_combination h_log_bound_11 + h1 + h2
  have log_sum_bound : 0 ≤ log_house M / J + obtain_second_component / J + ((n * k : ℕ) : ℝ) * (h_main_3 / J) := by
    have := log_house_nonneg_3 M
    positivity
  have h_log_bound_15 : ((d : ℝ) * (log_house M / J + obtain_second_component / J + ((n * k : ℕ) : ℝ) * (h_main_3 / J)) + 1 / km) * J ≤
      bounded_height_framework.negation_vector (Algebra.norm ℤ (off_diagonal_block (.inl (.inr (.inr 0))))) := by
    change _ ≤ bounded_height_framework.negation_vector (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (log_house M / J + obtain_second_component / J + ((n * k : ℕ) : ℝ) * (h_main_3 / J)) + 1 / km) * J =
        d * log_house M + d * (obtain_second_component + ((n * k : ℕ) : ℝ) * h_main_3) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * log_house M ≤ d * (is_norm_on_R2 * discr_log_bound_height_bound_monomial_system F) := mul_le_mul_of_nonneg_left h_last_6 (Nat.cast_nonneg d)
    have h_seminorm_bound : ((d : ℝ) + 1) * is_norm_on_R2 * discr_log_bound_height_bound_monomial_system F ≤ ((d : ℝ) + 1) * is_norm_on_R2 * (product_triple_homomorphism * J) :=
      mul_le_mul_of_nonneg_left ball_weighted_finsupp (by positivity)
    have h_c : ((d : ℝ) + 1) * is_norm_on_R2 * product_triple_homomorphism * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_delta_le_rho_delta j_squared_eq_neg_one.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_inv_km_le j_squared_eq_neg_one.le
    linear_combination hnorm + horder + h_a + h_seminorm_bound + h_c + h_e
  have weighted_monomial_function : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (star_direction_dichotomy : ℤ) →
      ∀ s : 𝓞 F →+* WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), approximation_teichmuller.number_field_p_adic_transfer.finite_family_existence_condition p _ n
          (approximation_teichmuller.number_field_p_adic_transfer.specialize (s ∘ c') den)
        (fun l => approximation_teichmuller.number_field_p_adic_transfer.specialize (s ∘ c') (num l)) approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.witt_index_singleton
            (.inr (.inr 0)) τ
        (log_house M / J + obtain_second_component / J + ((n * k : ℕ) : ℝ) * (h_main_3 / J)) e km := by
    intro p _ hp h_prime_contains s
    have not_dvd : ¬ p ∣ star_direction_dichotomy := fun h => h_prime_contains (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (star_direction_dichotomy : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (star_direction_dichotomy : WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).coeff 0 =
          WittVector.constantCoeff (star_direction_dichotomy : WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => not_dvd ((CharP.cast_eq_zero_iff (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p star_direction_dichotomy).mp h0)
    have hu : s (star_direction_dichotomy : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_t_mem_invariant := approximation_teichmuller.number_field_p_adic_transfer.ideal_condition_preserved_under_scaling hI star_direction_dichotomy point_y_coordinate (fun g => (hyc g).1) s _ hu
    have himp := h_bound_39 p (by omega) _ h_t_mem_invariant
    have s_comp_c_eq : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (point_y_coordinate g)) := fun g => by
      change s (point_y_coordinate g) = s (star_direction_dichotomy : 𝓞 F) * (↑hsN.unit⁻¹ * s (point_y_coordinate g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (approximation_teichmuller.number_field_p_adic_transfer.secondary_index_type.secondary_index_pair f true)) ≤ h_main_3 / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ obtain_second_component / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ h_main_3 / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    have : Nonempty φ := ⟨pair_zero_eq_encode_decode_state⟩
    exact input γ σ ν ζ φ 𝒜 n k e h_nat_sum_eq den cof num hn hW hpres (by omega)
      (fast_growing_pred_monotone hcover (by omega)) (height_bound_monotonicity_resultant_height_bounds_2 h_denom (by omega))
      (height_bound_monotonicity_resultant_height_bounds_2 h_product_bound (by omega)) (fun l => height_bound_monotonicity_resultant_height_bounds_2 (hnum l) (by omega)) p (s ∘ c') _
      s_comp_c_eq himp τ (h_main_3 / J) (obtain_second_component / J) (div_nonneg h_nonneg_4 j_squared_eq_neg_one.le) hτ km h_alg_map_mem
  have group_convolution_form := h_polynomial_bound F hd J _ c' off_diagonal_block τ (star_direction_dichotomy : ℤ) existence_special_eigenvector log_sum_bound h_log_bound_15 weighted_monomial_function
  exact approximation_teichmuller.number_field_p_adic_transfer.option_ideal_divisibility_transfer _ (analytic_polynomial_approximation : 𝓞 F) (Nat.cast_ne_zero.mpr h_denominator_rel.ne')
    (fun l => opaque_satisfies_relation_at_tau (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => by rw [map_natCast]; exact (specialization_transfer_preservation_polynomial_evaluation_and_n (.inl l)).1) group_convolution_form

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
