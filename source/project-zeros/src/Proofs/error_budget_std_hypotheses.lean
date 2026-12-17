module

public import Mathlib

@[expose] public section

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.error_budget_std_hypotheses

def single_element (k σ hi M T ϖ s : ℝ) : ℝ := k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T

structure Std (k σ lo hi M Θ T ϖ s Φ K : ℝ) : Prop where
  k_ge_one : 1 ≤ k
  sigma_lower_bound : 1 ≤ σ
  sigma_le_s : σ ≤ s
  one_le_m_plus_one : 1 ≤ M
  h_theta_lower_bound_2 : 2 ≤ Θ
  sc_T_lower_bound : 100 ≤ T
  theta_sq_le_phi : Θ ^ 2 ≤ Φ
  lo_pos_and_le_upper : 0 < lo
  lo_upper_bound_by_embedding : lo ≤ hi
  times_exp_le_beta_T_sq : 4 * hi ≤ k * σ
  weight_nonneg_x : 0 ≤ ϖ
  k_lower_bound_2 : 100 ≤ K

variable {k σ lo hi M Θ T ϖ s Φ K : ℝ}

theorem Std.sum_finite_index (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    0 ≤ k * hi * σ * ϖ ∧ 0 ≤ hi ^ 2 ∧ 0 ≤ M * k ^ 2 * s ∧ 0 ≤ k ^ 2 * σ ^ 2 / T := by
  have hk : 0 ≤ k := by linarith [h.k_ge_one]
  have hσ : 0 ≤ σ := by linarith [h.sigma_lower_bound]
  have hhi : 0 ≤ hi := by linarith [h.lo_pos_and_le_upper, h.lo_upper_bound_by_embedding]
  have hM : 0 ≤ M := by linarith [h.one_le_m_plus_one]
  have hs : 0 ≤ s := by linarith [h.sigma_lower_bound, h.sigma_le_s]
  have hT : 0 ≤ T := by linarith [h.sc_T_lower_bound]
  exact ⟨mul_nonneg (mul_nonneg (mul_nonneg hk hhi) hσ) h.weight_nonneg_x, sq_nonneg hi,
    mul_nonneg (mul_nonneg hM (sq_nonneg k)) hs, div_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg σ)) hT⟩

theorem error_budget_nonneg (h : Std k σ lo hi M Θ T ϖ s Φ K) : 0 ≤ single_element k σ hi M T ϖ s := by
  obtain ⟨t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en⟩ := h.sum_finite_index
  unfold single_element
  linarith

theorem Std.each_term_le_error_budget (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    k * hi * σ * ϖ ≤ single_element k σ hi M T ϖ s ∧ hi ^ 2 ≤ single_element k σ hi M T ϖ s ∧ M * k ^ 2 * s ≤ single_element k σ hi M T ϖ s ∧
      k ^ 2 * σ ^ 2 / T ≤ single_element k σ hi M T ϖ s := by
  obtain ⟨t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en⟩ := h.sum_finite_index
  unfold single_element
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Std.std_consequences (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    0 < k ∧ 0 < σ ∧ 0 < hi ∧ 1 ≤ M ∧ 0 < T⁻¹ ∧ T⁻¹ ≤ 1 ∧ 4 ≤ Φ ∧ Θ ≤ Φ ∧ 4 ≤ Φ * M ∧ 1 ≤ s ∧
      hi ≤ k * σ ∧ 1 ≤ M * k ^ 2 * s ∧ 0 ≤ Φ * M * single_element k σ hi M T ϖ s := by
  have hk := h.k_ge_one
  have hσ := h.sigma_lower_bound
  have hM := h.one_le_m_plus_one
  have hΘ := h.h_theta_lower_bound_2
  have h_3 := h.theta_sq_le_phi
  have hhi : 0 < hi := lt_of_lt_of_le h.lo_pos_and_le_upper h.lo_upper_bound_by_embedding
  have hs : 1 ≤ s := le_trans hσ h.sigma_le_s
  have transfer_prop_a : 1 ≤ k ^ 2 := one_le_pow₀ hk
  have hT : 1 ≤ T := by linarith [h.sc_T_lower_bound]
  have h_phi_equiv_fin : 4 ≤ Φ := by nlinarith
  have h_submodule_span : 4 ≤ Φ * M := by nlinarith
  refine ⟨by linarith, by linarith, hhi, hM, inv_pos.2 (by linarith), inv_le_one_of_one_le₀ hT, h_phi_equiv_fin,
    by nlinarith, h_submodule_span, hs, by linarith [h.times_exp_le_beta_T_sq], ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM transfer_prop_a) hs
  · exact mul_nonneg (by linarith) (error_budget_nonneg h)

theorem Std.error_budget_le_phi_M_times (h : Std k σ lo hi M Θ T ϖ s Φ K) {x : ℝ} (hx : x ≤ single_element k σ hi M T ϖ s) :
    x ≤ Φ * M * single_element k σ hi M T ϖ s := by
  obtain ⟨-, -, -, -, -, -, -, -, h_submodule_span, -, -, -, -⟩ := h.std_consequences
  exact hx.trans (le_mul_of_one_le_left (error_budget_nonneg h) (by linarith))

theorem Std.c_le_K_scaling (h : Std k σ lo hi M Θ T ϖ s Φ K) {c : ℝ} (hc : c ≤ K) :
    c * (Φ * M * single_element k σ hi M T ϖ s) ≤ K * Φ * M * single_element k σ hi M T ϖ s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, theta_in_nonunits⟩ := h.std_consequences
  have := mul_le_mul_of_nonneg_right hc theta_in_nonunits
  linarith

theorem Std.theta_M_k2_sigma_bound (h : Std k σ lo hi M Θ T ϖ s Φ K) {θ : ℝ} (hθ : θ ≤ Φ) :
    θ * (M * k ^ 2 * σ) ≤ Φ * M * (M * k ^ 2 * s) := by
  obtain ⟨hk, hσ, -, hM, -, -, h_phi_equiv_fin, h_3, -, -, -, -, -⟩ := h.std_consequences
  have h1 : M * k ^ 2 * σ ≤ M * k ^ 2 * s :=
    mul_le_mul_of_nonneg_left h.sigma_le_s (mul_nonneg (by linarith) (sq_nonneg k))
  have h2 : M * k ^ 2 * s ≤ M * (M * k ^ 2 * s) :=
    le_mul_of_one_le_left (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg k)) (by linarith [h.sigma_le_s])) hM
  have h3 : 0 ≤ M * k ^ 2 * σ := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg k)) hσ.le
  have := mul_le_mul hθ (h1.trans h2) h3 (by linarith)
  linarith

theorem Std.theta_M_x_bound (h : Std k σ lo hi M Θ T ϖ s Φ K) {θ x : ℝ} (hθ : θ ≤ Φ) (hx0 : 0 ≤ x)
    (hx : x ≤ single_element k σ hi M T ϖ s) : θ * M * x ≤ Φ * M * single_element k σ hi M T ϖ s := by
  obtain ⟨-, -, -, hM, -, -, h_phi_equiv_fin, -, -, -, -, -, -⟩ := h.std_consequences
  exact mul_le_mul (mul_le_mul_of_nonneg_right hθ (by linarith)) hx hx0 (by nlinarith)

theorem Std.k2_sigma2_over_T_bound (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    k * (k * σ) * (σ / T ^ 2) ≤ k ^ 2 * σ ^ 2 / T ∧ 0 ≤ k * (k * σ) * (σ / T ^ 2) := by
  obtain ⟨hk, hσ, -, -, height_of_finite_family_nonneg, height_eq_one_when_in_ring, -, -, -, -, -, -, -⟩ := h.std_consequences
  obtain ⟨-, -, -, symplectic_action_implies_matrix_en⟩ := h.sum_finite_index
  have valuation_subring_integral : 0 < T := by linarith [h.sc_T_lower_bound]
  have e : k * (k * σ) * (σ / T ^ 2) = k ^ 2 * σ ^ 2 / T * T⁻¹ := by field_simp
  refine ⟨?_, ?_⟩
  · rw [e]
    calc k ^ 2 * σ ^ 2 / T * T⁻¹ ≤ k ^ 2 * σ ^ 2 / T * 1 := mul_le_mul_of_nonneg_left height_eq_one_when_in_ring symplectic_action_implies_matrix_en
      _ = _ := mul_one _
  · rw [e]
    exact mul_nonneg symplectic_action_implies_matrix_en height_of_finite_family_nonneg.le

theorem k2_nz2_bound (h : Std k σ lo hi M Θ T ϖ s Φ K) {S indexed_case nz : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ M * Θ) (h_indexed_case_nonneg : 0 ≤ indexed_case)
    (cost_bound_scaled : indexed_case ^ 2 ≤ S + T⁻¹) (h_gen_preserved : 0 ≤ nz) (hnz : nz ≤ σ * indexed_case + (2 + σ / T ^ 2)) :
    k ^ 2 * nz ^ 2 ≤ k ^ 2 * (σ ^ 2 * S) + K * Φ * M * single_element k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, -, hM, height_of_finite_family_nonneg, height_eq_one_when_in_ring, h_phi_equiv_fin, h_3, h_submodule_span, hs1, -, obtain_last_3, theta_in_nonunits⟩ := h.std_consequences
  obtain ⟨-, -, card_le_two_pow_T, choice_complex_product_le⟩ := h.each_term_le_error_budget
  obtain ⟨-, -, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en⟩ := h.sum_finite_index
  have analytic_approx : 1 ≤ T := by linarith [h.sc_T_lower_bound]
  have valuation_subring_integral : 0 < T := by linarith
  have hΘ := h.h_theta_lower_bound_2
  have h_card_bound_59 : 2 ≤ M * Θ := by nlinarith
  have hu0 : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  have h_perm_eighth : σ / T ^ 2 ≤ σ := div_le_self hσ.le (one_le_pow₀ analytic_approx)
  have h_indexed_le_bound : indexed_case ≤ M * Θ := by nlinarith [sq_nonneg (indexed_case - 1)]
  have transfer_prop_a : 0 ≤ k ^ 2 := sq_nonneg k
  have derivation_pair_in_closure : nz ^ 2 ≤ (σ * indexed_case + (2 + σ / T ^ 2)) ^ 2 := pow_le_pow_left₀ h_gen_preserved hnz 2
  have total_scale := mul_le_mul_of_nonneg_left derivation_pair_in_closure transfer_prop_a
  have power_p_minus_one_in_closure : k ^ 2 * σ ^ 2 * indexed_case ^ 2 ≤ k ^ 2 * σ ^ 2 * (S + T⁻¹) :=
    mul_le_mul_of_nonneg_left cost_bound_scaled (mul_nonneg transfer_prop_a (sq_nonneg σ))
  have k_sigma_bound : k ^ 2 * σ ^ 2 * T⁻¹ ≤ single_element k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact choice_complex_product_le
  have f1 : k ^ 2 * σ * indexed_case ≤ k ^ 2 * σ * (M * Θ) := mul_le_mul_of_nonneg_left h_indexed_le_bound (mul_nonneg transfer_prop_a hσ.le)
  have q_factor := h.theta_M_k2_sigma_bound h_3
  have h_card_le_threshold : Φ * M * (M * k ^ 2 * s) ≤ Φ * M * single_element k σ hi M T ϖ s := mul_le_mul_of_nonneg_left card_le_two_pow_T (by nlinarith)
  have f2 : k ^ 2 * σ * indexed_case * (σ / T ^ 2) ≤ k ^ 2 * σ * (M * Θ) * (σ / T ^ 2) := mul_le_mul_of_nonneg_right f1 hu0
  obtain ⟨x1, x0⟩ := h.k2_sigma2_over_T_bound
  have h_witness_15 := h.theta_M_x_bound h_3 x0 (x1.trans choice_complex_product_le)
  have swap_first_second_components : k ^ 2 ≤ M * k ^ 2 * s := by
    have a1 : k ^ 2 ≤ M * k ^ 2 := le_mul_of_one_le_left transfer_prop_a hM
    have a2 : M * k ^ 2 ≤ M * k ^ 2 * s := le_mul_of_one_le_right (by nlinarith) hs1
    linarith
  have pair_four_eq_and : k ^ 2 * (σ / T ^ 2) ≤ M * k ^ 2 * s := by
    have a1 : k ^ 2 * (σ / T ^ 2) ≤ k ^ 2 * σ := mul_le_mul_of_nonneg_left h_perm_eighth transfer_prop_a
    have a2 : k ^ 2 * σ ≤ k ^ 2 * s := mul_le_mul_of_nonneg_left h.sigma_le_s transfer_prop_a
    have a3 : k ^ 2 * s ≤ M * (k ^ 2 * s) := le_mul_of_one_le_left (by nlinarith) hM
    linarith
  have pair_five_eq_ex : k ^ 2 * (σ / T ^ 2) ^ 2 ≤ k ^ 2 * σ ^ 2 / T := by
    have e : k ^ 2 * (σ / T ^ 2) ^ 2 = k ^ 2 * σ ^ 2 / T * (T ^ 3)⁻¹ := by field_simp <;> ring
    rw [e]
    calc k ^ 2 * σ ^ 2 / T * (T ^ 3)⁻¹ ≤ k ^ 2 * σ ^ 2 / T * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)) symplectic_action_implies_matrix_en
      _ = _ := mul_one _
  have eta2_over_eta3_cubed := h.error_budget_le_phi_M_times (swap_first_second_components.trans card_le_two_pow_T)
  have analytic_zeta_polynomial_dependence_result := h.error_budget_le_phi_M_times (pair_four_eq_and.trans card_le_two_pow_T)
  have integer_null_vector_existence_result := h.error_budget_le_phi_M_times (pair_five_eq_ex.trans choice_complex_product_le)
  have auxiliary_lie_divisor_coefficient_bound := h.error_budget_le_phi_M_times k_sigma_bound
  have matrix_to_function_main_approximation_existence := h.c_le_K_scaling (c := 16) (by linarith [h.k_lower_bound_2])
  have ex : k ^ 2 * (σ * indexed_case + (2 + σ / T ^ 2)) ^ 2 = k ^ 2 * σ ^ 2 * indexed_case ^ 2 + 4 * (k ^ 2 * σ * indexed_case) +
      2 * (k ^ 2 * σ * indexed_case * (σ / T ^ 2)) + 4 * k ^ 2 + 4 * (k ^ 2 * (σ / T ^ 2)) + k ^ 2 * (σ / T ^ 2) ^ 2 := by ring
  rw [ex] at total_scale
  linarith

theorem F_bound_with_error_budget (h : Std k σ lo hi M Θ T ϖ s Φ K) {S Dg F phi_param : ℝ} (nonneg_bound_3 : 0 ≤ phi_param) (theta_in_adjoin : phi_param ≤ Φ)
    (hF : F ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + phi_param * M * (hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T)) :
    F ≤ k ^ 2 * (σ ^ 2 * S) - 2 * k * (σ * Dg) + K * Φ * M * single_element k σ hi M T ϖ s := by
  obtain ⟨-, -, -, hM, -, -, h_phi_equiv_fin, -, -, -, -, -, -⟩ := h.std_consequences
  obtain ⟨t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en⟩ := h.sum_finite_index
  have opaque_X_property_from_group_data : hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T ≤ single_element k σ hi M T ϖ s := by unfold single_element; linarith
  have h2 := h.theta_M_x_bound theta_in_adjoin (by linarith) opaque_X_property_from_group_data
  have h3 := h.c_le_K_scaling (c := 1) (by linarith [h.k_lower_bound_2])
  linarith

theorem discriminant_bound_error_budget_std_hypotheses (h : Std k σ lo hi M Θ T ϖ s Φ K) (variable_in_iterated_poly_has_degree_one : ℝ) (c_le_x : 0 ≤ variable_in_iterated_poly_has_degree_one) (hK : 16 * variable_in_iterated_poly_has_degree_one + 3 ≤ K)
    {S indexed_case approx_construction frame_param defect_term : ℝ} (cost_bound_scaled : indexed_case ^ 2 ≤ S + T⁻¹) (bounded_integer_matrix_span : 2 * (k * σ) * frame_param - (k * σ) ^ 2 * indexed_case ^ 2 ≤ approx_construction ^ 2)
    (hip : k * σ * S + defect_term - (variable_in_iterated_poly_has_degree_one * Θ ^ 2 * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * √M) + k * σ * T⁻¹) ≤ frame_param) :
    k ^ 2 * (σ ^ 2 * S) + 2 * k * σ * defect_term - K * Φ * M * single_element k σ hi M T ϖ s ≤ approx_construction ^ 2 := by
  obtain ⟨hk, hσ, hhi, hM, height_of_finite_family_nonneg, height_eq_one_when_in_ring, h_phi_equiv_fin, h_3, h_submodule_span, hs1, w_2, obtain_last_3, theta_in_nonunits⟩ := h.std_consequences
  obtain ⟨choice_2_aI1_n1_le_k0_2T, -, card_le_two_pow_T, choice_complex_product_le⟩ := h.each_term_le_error_budget
  obtain ⟨t1, -, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en⟩ := h.sum_finite_index
  have from_membership := h.k_ge_one
  have h_card_bound_25 : 0 ≤ k * σ := mul_nonneg hk.le hσ.le
  have mf_height_exponent_bound : Θ ^ 2 ≤ Φ := h.theta_sq_le_phi
  have phi_m_nonneg : 0 ≤ Φ * M := by linarith
  obtain ⟨x1, x0⟩ := h.k2_sigma2_over_T_bound
  have h_eval_ne_zero_2 : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  obtain ⟨u, hu⟩ : ∃ u, u = σ / T ^ 2 := ⟨_, rfl⟩
  rw [← hu] at hip x0 x1 h_eval_ne_zero_2
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (k + 1) * (2 + u) * √M := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = variable_in_iterated_poly_has_degree_one * Θ ^ 2 * (M * (hi * ϖ + k) + Q) + k * σ * T⁻¹ := ⟨_, rfl⟩
  rw [← hQ, ← hE] at hip
  have hc0 : 0 ≤ 2 + u := by linarith
  have hsq : √M ≤ M := by nlinarith [Real.sq_sqrt (show 0 ≤ M by linarith), Real.sqrt_nonneg M]
  have q_bracket_bound : Q ≤ 2 * k * (2 + u) * M := by
    rw [hQ]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hc0) hsq (Real.sqrt_nonneg _)
      (mul_nonneg (by linarith) hc0)
  have h_bound_78 : 0 ≤ variable_in_iterated_poly_has_degree_one * Θ ^ 2 := mul_nonneg c_le_x (sq_nonneg Θ)
  have pm_identity : 2 * (k * σ) * (variable_in_iterated_poly_has_degree_one * Θ ^ 2 * Q) ≤ 2 * (k * σ) * (variable_in_iterated_poly_has_degree_one * Θ ^ 2 * (2 * k * (2 + u) * M)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q_bracket_bound h_bound_78) (by linarith)
  have cross_identity_one : 2 * (k * σ) * E + (k * σ) ^ 2 * T⁻¹ = 2 * variable_in_iterated_poly_has_degree_one * (Θ ^ 2 * M * (k * hi * σ * ϖ)) +
      2 * variable_in_iterated_poly_has_degree_one * (Θ ^ 2 * (M * k ^ 2 * σ)) + 2 * (k * σ) * (variable_in_iterated_poly_has_degree_one * Θ ^ 2 * Q) + 3 * (k ^ 2 * σ ^ 2 * T⁻¹) := by
    rw [hE]; ring
  have cross_identity_two : 2 * (k * σ) * (variable_in_iterated_poly_has_degree_one * Θ ^ 2 * (2 * k * (2 + u) * M)) =
      8 * variable_in_iterated_poly_has_degree_one * (Θ ^ 2 * (M * k ^ 2 * σ)) + 4 * variable_in_iterated_poly_has_degree_one * (Θ ^ 2 * M * (k * (k * σ) * u)) := by ring
  have k_sigma_bound : k ^ 2 * σ ^ 2 * T⁻¹ ≤ single_element k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact choice_complex_product_le
  have a1 := mul_le_mul_of_nonneg_left (h.theta_M_x_bound mf_height_exponent_bound t1 choice_2_aI1_n1_le_k0_2T) c_le_x
  have a2 := mul_le_mul_of_nonneg_left
    ((h.theta_M_k2_sigma_bound mf_height_exponent_bound).trans (mul_le_mul_of_nonneg_left card_le_two_pow_T phi_m_nonneg)) c_le_x
  have a3 := mul_le_mul_of_nonneg_left (h.theta_M_x_bound mf_height_exponent_bound x0 (x1.trans choice_complex_product_le)) c_le_x
  have ackermann_bound_by_A := h.error_budget_le_phi_M_times k_sigma_bound
  have matrix_to_function_main_approximation_existence := h.c_le_K_scaling (c := 16 * variable_in_iterated_poly_has_degree_one + 3) hK
  have key : 2 * (k * σ) * E + (k * σ) ^ 2 * T⁻¹ ≤ K * Φ * M * single_element k σ hi M T ϖ s := by
    rw [cross_identity_one]
    have := pm_identity.trans_eq cross_identity_two
    linarith
  have l1 := mul_le_mul_of_nonneg_left hip (by linarith : 0 ≤ 2 * (k * σ))
  have choice_q_H_pi_bound : (k * σ) ^ 2 * indexed_case ^ 2 ≤ (k * σ) ^ 2 * (S + T⁻¹) := mul_le_mul_of_nonneg_left cost_bound_scaled (sq_nonneg _)
  linarith

theorem negative_linear_bound (h : Std k σ lo hi M Θ T ϖ s Φ K) {ms mU left_mul_end h_right_mul_end x_right : ℝ} (hm : ms = mU + left_mul_end) (hm0 : 0 ≤ ms)
    (quadratic_form_real_part_nonnegativity : 0 ≤ h_right_mul_end) (hn : h_right_mul_end ^ 2 ≤ M * Θ) (hsum : k * (-(σ * (ms + T⁻¹)) - (2 + σ / T ^ 2) * h_right_mul_end) ≤ x_right) :
    -(k * hi * (σ * left_mul_end + σ * mU)) - K * Φ * M * single_element k σ hi M T ϖ s ≤ hi * x_right := by
  obtain ⟨hk, hσ, hhi, hM, height_of_finite_family_nonneg, height_eq_one_when_in_ring, h_phi_equiv_fin, h_3, h_submodule_span, hs1, w_2, obtain_last_3, theta_in_nonunits⟩ := h.std_consequences
  obtain ⟨-, -, card_le_two_pow_T, choice_complex_product_le⟩ := h.each_term_le_error_budget
  have hΘ := h.h_theta_lower_bound_2
  have h_card_bound_59 : 1 ≤ M * Θ := by nlinarith
  have hnle : h_right_mul_end ≤ M * Θ := by nlinarith
  have hu0 : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  have e0 := mul_le_mul_of_nonneg_left hsum hhi.le
  have k_sigma_bound : k ^ 2 * σ ^ 2 * T⁻¹ ≤ single_element k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact choice_complex_product_le
  have a1 : k * σ * T⁻¹ * hi ≤ k * σ * T⁻¹ * (k * σ) :=
    mul_le_mul_of_nonneg_left w_2 (mul_nonneg (mul_nonneg hk.le hσ.le) height_of_finite_family_nonneg.le)
  have h_digit_weighted := h.error_budget_le_phi_M_times k_sigma_bound
  have h_scaled_le_scaled : k * hi ≤ k * (k * σ) := mul_le_mul_of_nonneg_left w_2 hk.le
  have a2 : k * hi * h_right_mul_end ≤ k * (k * σ) * (M * Θ) :=
    mul_le_mul h_scaled_le_scaled hnle quadratic_form_real_part_nonnegativity (mul_nonneg hk.le (mul_nonneg hk.le hσ.le))
  have a2' := (h.theta_M_k2_sigma_bound h_3).trans (mul_le_mul_of_nonneg_left card_le_two_pow_T (by nlinarith))
  have a3 : k * hi * (σ / T ^ 2) * h_right_mul_end ≤ k * (k * σ) * (σ / T ^ 2) * (M * Θ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h_scaled_le_scaled hu0) hnle quadratic_form_real_part_nonnegativity
      (mul_nonneg (mul_nonneg hk.le (mul_nonneg hk.le hσ.le)) hu0)
  obtain ⟨x1, x0⟩ := h.k2_sigma2_over_T_bound
  have h_iterate_bound_8 := h.theta_M_x_bound h_3 x0 (x1.trans choice_complex_product_le)
  have matrix_to_function_main_approximation_existence := h.c_le_K_scaling (c := 4) (by linarith [h.k_lower_bound_2])
  subst hm
  linarith

theorem ny_squared_bound (h : Std k σ lo hi M Θ T ϖ s Φ K) {ny h_finite_place_log : ℝ} (norm_nonneg_shifted : 0 ≤ ny) (hny : ny ≤ hi * h_finite_place_log + 2)
    (h_choose_second : 0 ≤ h_finite_place_log) (log_lead_exists : h_finite_place_log ^ 2 ≤ M * Θ) : ny ^ 2 ≤ K * Φ * M * single_element k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, hhi, hM, height_of_finite_family_nonneg, height_eq_one_when_in_ring, h_phi_equiv_fin, h_3, h_submodule_span, hs1, w_2, obtain_last_3, theta_in_nonunits⟩ := h.std_consequences
  obtain ⟨-, choice_a_n1_bound, card_le_two_pow_T, -⟩ := h.each_term_le_error_budget
  have e1 : ny ^ 2 ≤ (hi * h_finite_place_log + 2) ^ 2 := pow_le_pow_left₀ norm_nonneg_shifted hny 2
  have e2 : (hi * h_finite_place_log + 2) ^ 2 ≤ 2 * (hi ^ 2 * h_finite_place_log ^ 2) + 8 := by nlinarith [sq_nonneg (hi * h_finite_place_log - 2)]
  have eval_rename_sum_inr_eq_aeval_map : hi ^ 2 * h_finite_place_log ^ 2 ≤ hi ^ 2 * (M * Θ) := mul_le_mul_of_nonneg_left log_lead_exists (sq_nonneg hi)
  have bounded_rational_projection_from_linear_map := h.theta_M_x_bound h_3 (sq_nonneg hi) choice_a_n1_bound
  have nonzero_weight_existence_main_implication_chains_2 : (8 : ℝ) ≤ 2 * (Φ * M * (M * k ^ 2 * s)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h_submodule_span) (sub_nonneg.2 obtain_last_3)]
  have h_weight : Φ * M * (M * k ^ 2 * s) ≤ Φ * M * single_element k σ hi M T ϖ s := mul_le_mul_of_nonneg_left card_le_two_pow_T (by linarith)
  have matrix_to_function_main_approximation_existence := h.c_le_K_scaling (c := 4) (by linarith [h.k_lower_bound_2])
  linarith

theorem square_le_implies_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by nlinarith

theorem bound_under_std_conditions (h : Std k σ lo hi M Θ T ϖ s Φ K) {S Dg approx_construction phi_param : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ M * Θ)
    (h_valuation_bound_6 : -(M * Θ * hi) ≤ Dg) (nonneg_bound_3 : 0 ≤ phi_param) (theta_in_adjoin : phi_param ≤ Φ) (symplectic_denominator_bound_polynomial : 0 ≤ approx_construction)
    (bounded_integer_matrix_span : approx_construction ^ 2 ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + phi_param * M * (hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T)) :
    2 * approx_construction ≤ K * Φ * M * single_element k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, hhi, hM, height_of_finite_family_nonneg, height_eq_one_when_in_ring, h_phi_equiv_fin, h_3, h_submodule_span, hs1, w_2, obtain_last_3, theta_in_nonunits⟩ := h.std_consequences
  obtain ⟨-, -, card_le_two_pow_T, -⟩ := h.each_term_le_error_budget
  obtain ⟨t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en⟩ := h.sum_finite_index
  have hΘ := h.h_theta_lower_bound_2
  have h_card_bound_25 : 0 ≤ k * σ := mul_nonneg hk.le hσ.le
  have hB0 := error_budget_nonneg h
  have hB1 : 1 ≤ single_element k σ hi M T ϖ s := obtain_last_3.trans card_le_two_pow_T
  have opaque_X_property_from_group_data : hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T ≤ single_element k σ hi M T ϖ s := by unfold single_element; linarith
  have d3 := h.theta_M_x_bound theta_in_adjoin (by linarith) opaque_X_property_from_group_data
  have d1 : k ^ 2 * σ ^ 2 * S ≤ k ^ 2 * σ ^ 2 * (M * Θ) := mul_le_mul_of_nonneg_left hS (by positivity)
  have d2 : 2 * k * σ * (-Dg) ≤ 2 * k * σ * (M * Θ * hi) :=
    mul_le_mul_of_nonneg_left (neg_le.mp h_valuation_bound_6) (by linarith)
  have complex_sum_bounded_by : 2 * k * σ * (M * Θ) * hi ≤ 2 * k * σ * (M * Θ) * (k * σ / 4) :=
    mul_le_mul_of_nonneg_left (by linarith [h.times_exp_le_beta_T_sq]) (mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
  have e1 : k * σ ≤ single_element k σ hi M T ϖ s := by
    have a1 : k * σ ≤ k * s := mul_le_mul_of_nonneg_left h.sigma_le_s hk.le
    have a2 := mul_le_mul_of_nonneg_right h.k_ge_one (mul_nonneg hk.le (by linarith : (0 : ℝ) ≤ s))
    have a3 : k ^ 2 * s ≤ M * (k ^ 2 * s) := le_mul_of_one_le_left (mul_nonneg (sq_nonneg k) (by linarith)) hM
    linarith
  have derivation_six_is_zero : (k * σ) ^ 2 ≤ single_element k σ hi M T ϖ s ^ 2 := pow_le_pow_left₀ h_card_bound_25 e1 2
  have h_scaled_bound_13 : (k * σ) ^ 2 * (M * Θ) ≤ single_element k σ hi M T ϖ s ^ 2 * (Φ * M) :=
    mul_le_mul derivation_six_is_zero (by have := mul_le_mul_of_nonneg_left h_3 (by linarith : (0 : ℝ) ≤ M); linarith)
      (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have h_valid_pair : 4 ≤ Φ * M * single_element k σ hi M T ϖ s := by
    have := mul_le_mul h_submodule_span hB1 (by norm_num) (by linarith); linarith
  have h_d8 : 4 * (Φ * M * single_element k σ hi M T ϖ s ^ 2) ≤ (Φ * M) * (Φ * M * single_element k σ hi M T ϖ s ^ 2) :=
    mul_le_mul_of_nonneg_right h_submodule_span (mul_nonneg (by linarith) (sq_nonneg _))
  have h_derivation_result : 4 * (Φ * M * single_element k σ hi M T ϖ s) ≤ (Φ * M * single_element k σ hi M T ϖ s) * (Φ * M * single_element k σ hi M T ϖ s) :=
    mul_le_mul_of_nonneg_right h_valid_pair theta_in_nonunits
  have hK2 : (10000 : ℝ) ≤ K ^ 2 := by
    have := mul_le_mul h.k_lower_bound_2 h.k_lower_bound_2 (by norm_num) (by linarith [h.k_lower_bound_2]); linarith
  have iterated_shift_composition := mul_le_mul_of_nonneg_right hK2 (sq_nonneg (Φ * M * single_element k σ hi M T ϖ s))
  have hsq : (2 * approx_construction) ^ 2 ≤ (K * Φ * M * single_element k σ hi M T ϖ s) ^ 2 := by linarith
  have hW : 0 ≤ K * Φ * M * single_element k σ hi M T ϖ s := by
    have := h.c_le_K_scaling (c := 0) (by linarith [h.k_lower_bound_2]); linarith
  exact square_le_implies_le hW hsq

end spectral_character_approximation.global_zeta_properties.error_budget_std_hypotheses
