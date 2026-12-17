import Proofs.number_field_weil_height
import Proofs.house_bound_number_field
import Proofs.padic_valuation_norm_bounds
import Proofs.height_bound_param
import Proofs.minkowski_height_factorization
import Proofs.mobius_iteration_norm_bound
import Proofs.weil_height_bounds
import Proofs.ideal_norm_height_bounds
import Proofs.regulator_factorization
import Proofs.stage_threshold_bounds

section

noncomputable section

namespace multivariate_polynomial_homogeneous.weil_height_bounds_2

open NumberField Module

private theorem exists_element_with_property_R {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    {X : F} (h_log_height_nonneg_3 : X ≠ 0) (hX1 : X ≠ 1)
    (hX : ∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) :
    ∃ R : number_field_structure_weil_height_bounds F r, R.weak_weight_structure X := by
  obtain ⟨a, c, hc, hac, span_2, mul_e2_eq_self, tower_function_growth_tower_construction, hnc, hgcd⟩ :=
    bounded_element_integral_approximation_weil_height_bounds X (3 * finrank ℚ F + 1) (by positivity) hX
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hc
  have ha : a ≠ 0 := by
    rintro rfl
    exact mul_ne_zero h_log_height_nonneg_3 hcF (by simpa using hac.symm)
  have hb : c - a ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    exact hX1 (mul_right_cancel₀ hcF (by rw [← hac, one_mul]))
  have delta_bound_hypothesis := height_sum_inequality_weil_height_bounds a c ha hc hb
  rw [hac, mul_div_cancel_right₀ _ hcF] at delta_bound_hypothesis
  obtain ⟨twisted_action_on_triple, le_add_dup, a₂, hna, le_add_dup_2, idempotent_commutes_with_a, idempotent_prop, h_idempotent_4⟩ := exists_of_x r hr a ha
  obtain ⟨ub, nb, b₂, hnb, h_bound_17, matrix_dim, h_exists_6, h_b_bound⟩ := exists_of_x r hr (c - a) hb
  obtain ⟨nonunit_shift_preserves_nonunit, implies_E, c₂, nonunit_shift_result, sc₁, e_map_i_idempotent, sc₂, sc₃⟩ := exists_of_x r hr c hc
  obtain ⟨ζ, α, property_B_monotone_in_R, hsa, eα, aux_bound⟩ := algebraic_integer_factorization_bound r (by omega) a ha
  obtain ⟨ξ, β, eval_sum_poly, quadratic_form_bound_by_rank, eβ, aux_bound_height_house⟩ := algebraic_integer_factorization_bound r (by omega) (c - a) hb
  obtain ⟨s₀, t₀, M₀, hM, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, log_m0_bound, house_bound_2⟩ := two_generator_ideal_integer_bound a c hc
  exact ⟨⟨a, c, twisted_action_on_triple, ub, nonunit_shift_preserves_nonunit, le_add_dup, nb, implies_E, a₂, b₂, c₂, ζ, α, ξ, β, property_B_monotone_in_R, eval_sum_poly, s₀, t₀, M₀, idempotent_commutes_with_a, matrix_dim, e_map_i_idempotent, eα,
      eβ, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, hc, hna, hnb, nonunit_shift_result, hsa, quadratic_form_bound_by_rank, hM⟩,
    { hX := hac, ha, hb, span_2, mul_e2_eq_self, tower_function_growth_tower_construction, implies_E := hnc, gcd := hgcd, max_distance := delta_bound_hypothesis.trans (by gcongr)
      property_B_monotone_in_R := ⟨le_add_dup_2, idempotent_prop, h_idempotent_4⟩, eval_sum_poly := ⟨h_bound_17, h_exists_6, h_b_bound⟩, sc := ⟨sc₁, sc₂, sc₃⟩, aux_bound, aux_bound_height_house, log_m0_bound, house_bound_2 }⟩

private theorem height_inequality_under_weak_weight_structure {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    (δ : ℝ) (X : F) (R : number_field_structure_weil_height_bounds F r) (hR : R.weak_weight_structure X)
    (sieve_nonzero_cond : δ * diophantine_approximation_height_bounds.ht X - (7 * finrank ℚ F + 5) ≤ diophantine_approximation_height_bounds.ht X - diophantine_approximation_height_bounds.normalized_varying_places_height X)
    (h_det_norm_lower_bound : (cubic_bound_constant_scaled (finrank ℚ F) r : ℝ) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ≤ diophantine_approximation_height_bounds.ht X) :
    bounded_height_framework.height_bound_monomial_system.solution_constraints (finrank ℚ F) r δ (diophantine_approximation_height_bounds.ht X) (cubic_bound_constant_scaled (finrank ℚ F) r * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F)
        (evaluation_vector_weil_height_bounds R) := by
  obtain ⟨cubic_diophantine_bound_for_helper_fn, h_cell_property, hunit, h_j_bound_2⟩ := main_height_bound_bundle r hr X R hR h_det_norm_lower_bound
  obtain ⟨hc, hm, hnc, hlo, hhi⟩ := main_norm_inequality_chain r hr δ X R hR sieve_nonzero_cond h_det_norm_lower_bound
  exact ⟨aeval_relations_vanish R, ⟨hc, hm⟩, cubic_diophantine_bound_for_helper_fn, h_cell_property, hunit, h_j_bound_2, hnc, hlo, hhi⟩

private theorem lower_bound_weil_height_bounds (d r : ℕ) : 5 ≤ cubic_bound_constant_scaled d r := by
  have := Nat.one_le_pow 3 (d + 1) d.succ_pos
  unfold cubic_bound_constant_scaled cubic_bound_constant
  linarith [Nat.zero_le ((d + 1) * r ^ 4)]

theorem height_bound_property_combined_bound : bounded_height_framework.height_bound_monomial_system.height_bound_property_height_bound_monomial_system cubic_bound_constant_scaled := by
  intro F _ _ d r hd hr δ x h_delta_nonneg hδ1 _ _ delta_bound_hypothesis h_det_norm_lower_bound
  subst hd
  have h5 : (5 : ℝ) ≤ cubic_bound_constant_scaled (finrank ℚ F) r * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F :=
    (Nat.cast_le.2 (lower_bound_weil_height_bounds _ r)).trans
      (le_mul_of_one_le_right (by positivity) (discriminant_log_bound_at_least_one_multivariate_polynomial_homogeneous F))
  obtain ⟨X, h_log_height_nonneg_3, hX1, hX, x_eq_phi_zero, sieve_nonzero_cond⟩ :=
    exists_good_element_weil_height_bounds x δ h_delta_nonneg.le hδ1 delta_bound_hypothesis (h5.trans h_det_norm_lower_bound)
  obtain ⟨R, hR⟩ := exists_element_with_property_R r hr h_log_height_nonneg_3 hX1 hX
  exact ⟨diophantine_approximation_height_bounds.ht X, evaluation_vector_weil_height_bounds R, x_eq_phi_zero, height_inequality_under_weak_weight_structure r hr _ X R hR sieve_nonzero_cond (h_det_norm_lower_bound.trans x_eq_phi_zero)⟩

end multivariate_polynomial_homogeneous.weil_height_bounds_2
