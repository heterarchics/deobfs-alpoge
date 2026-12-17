module

public import Proofs.diophantine_sieve_data

@[expose] public section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.complex_inequality_bound

theorem complex_inequality_bound_2 {h N M n r r' ρ h_param_2 C₁ C₃ E D h_growth_cond growth_condition_siegel_parabolic_covering valuation_height_diophantine_approximation dirichlet_finite_generation_span_products S eq eA e' ε L A K₁ : ℝ}
    (hh : 0 ≤ h) (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 1 ≤ n) (hr : 0 ≤ r) (hrn : r ≤ n) (hr' : 0 ≤ r')
    (hA : 0 ≤ A) (flat_instance_2 : r' ≤ A * n) (hρ : ρ = r' + 2 * r) (h_last_arg_2 : 0 ≤ h_param_2) (hC₁ : 0 ≤ C₁) (nd_coeff_result : 0 ≤ C₃)
    (hE : 0 ≤ E) (l_pos : 0 ≤ L) (complexification_tensor_lift : L ≤ 1)
    (hD : D ≤ h * h_growth_cond * (eq * L) + h_param_2 * h * M * (E + n ^ 2))
    (hS0 : 0 ≤ S) (hS : S ≤ r' + 1) (h_holomorphic_inv : S * h_growth_cond = growth_condition_siegel_parabolic_covering) (monic_mapped : valuation_height_diophantine_approximation + dirichlet_finite_generation_span_products = growth_condition_siegel_parabolic_covering)
    (jordan_hom_nonneg : 0 ≤ valuation_height_diophantine_approximation) (h_int_structure : valuation_height_diophantine_approximation ≤ M * (r' + 1) * r) (h_span_nonneg : 0 ≤ dirichlet_finite_generation_span_products) (hWp : dirichlet_finite_generation_span_products ≤ M * (r' + 1) * r)
    (he'0 : e' ≤ eq) (coroot_commutes_with_other_e : eq - e' ≤ 3 * r' + 2 * n) (h_ea_le_eq : eA ≤ eq) (h_result_13 : eq - eA ≤ (h_param_2 + 9) * n + 3 * r')
    (hK₁ : 0 ≤ K₁) (hε : ε * n * (e' * L) ^ 2 ≤ K₁ * n ^ 2) :
    N * (S * D + C₁ * h * (M * (r' + 1)) * ρ * (h_param_2 * r + 1) + h - h * valuation_height_diophantine_approximation * e' * L) +
        C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2) + h ≤
      h * (N * dirichlet_finite_generation_span_products) * (eA * L) +
        ((6 * A + 11 + 2 * h_param_2) + C₁ * (A + 2) * (h_param_2 + 1) + 2 + C₃ * (1 + K₁)) * h * (M * (r' + 1) * N) *
          (E + n ^ 2) := by
  have omega1_relation : 0 ≤ M := by linarith
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  have quadratic_form_real_part_nonnegativity : 0 ≤ n := by linarith
  have hr1 : 0 ≤ r' + 1 := by linarith
  have hF : 0 ≤ E + n ^ 2 := add_nonneg hE (sq_nonneg n)
  have log_lead_exists : n ^ 2 ≤ E + n ^ 2 := by linarith
  have hMr : 0 ≤ M * (r' + 1) := mul_nonneg omega1_relation hr1
  have hB : 0 ≤ h * M * (r' + 1) := mul_nonneg (mul_nonneg hh omega1_relation) hr1
  have hP : 0 ≤ h * M * (r' + 1) * N := mul_nonneg hB valuation_bound_submodule_2
  have h1 : S * D ≤ h * (valuation_height_diophantine_approximation + dirichlet_finite_generation_span_products) * (eq * L) + h_param_2 * (h * M * (r' + 1) * (E + n ^ 2)) := by
    have hc : 0 ≤ h_param_2 * h * M * (E + n ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg h_last_arg_2 hh) omega1_relation) hF
    calc S * D ≤ S * (h * h_growth_cond * (eq * L) + h_param_2 * h * M * (E + n ^ 2)) :=
          mul_le_mul_of_nonneg_left hD hS0
      _ = h * (S * h_growth_cond) * (eq * L) + S * (h_param_2 * h * M * (E + n ^ 2)) := by ring
      _ ≤ h * (S * h_growth_cond) * (eq * L) + (r' + 1) * (h_param_2 * h * M * (E + n ^ 2)) :=
          by linarith [mul_le_mul_of_nonneg_right hS hc]
      _ = h * (valuation_height_diophantine_approximation + dirichlet_finite_generation_span_products) * (eq * L) + h_param_2 * (h * M * (r' + 1) * (E + n ^ 2)) := by
          rw [h_holomorphic_inv, ← monic_mapped]; ring
  have h2 : h * valuation_height_diophantine_approximation * ((eq - e') * L) ≤ (3 * A + 2) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : (eq - e') * L ≤ (3 * A + 2) * n := by
      have : (eq - e') * L ≤ eq - e' := mul_le_of_le_one_right (by linarith) complexification_tensor_lift
      linarith
    have a2 : valuation_height_diophantine_approximation ≤ M * (r' + 1) * n := h_int_structure.trans (mul_le_mul_of_nonneg_left hrn hMr)
    calc h * valuation_height_diophantine_approximation * ((eq - e') * L) ≤ h * (M * (r' + 1) * n) * ((3 * A + 2) * n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left a2 hh) a1 (mul_nonneg (by linarith) l_pos)
            (mul_nonneg hh (mul_nonneg hMr quadratic_form_real_part_nonnegativity))
      _ = (3 * A + 2) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h3 : h * dirichlet_finite_generation_span_products * ((eq - eA) * L) ≤ (h_param_2 + 9 + 3 * A) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : (eq - eA) * L ≤ (h_param_2 + 9 + 3 * A) * n := by
      have : (eq - eA) * L ≤ eq - eA := mul_le_of_le_one_right (by linarith) complexification_tensor_lift
      linarith
    have a2 : dirichlet_finite_generation_span_products ≤ M * (r' + 1) * n := hWp.trans (mul_le_mul_of_nonneg_left hrn hMr)
    calc h * dirichlet_finite_generation_span_products * ((eq - eA) * L) ≤ h * (M * (r' + 1) * n) * ((h_param_2 + 9 + 3 * A) * n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left a2 hh) a1 (mul_nonneg (by linarith) l_pos)
            (mul_nonneg hh (mul_nonneg hMr quadratic_form_real_part_nonnegativity))
      _ = (h_param_2 + 9 + 3 * A) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h4 : C₁ * h * (M * (r' + 1)) * ρ * (h_param_2 * r + 1) ≤
      C₁ * (A + 2) * (h_param_2 + 1) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : ρ ≤ (A + 2) * n := by rw [hρ]; linarith
    have a2 : h_param_2 * r + 1 ≤ (h_param_2 + 1) * n := by
      have : h_param_2 * r ≤ h_param_2 * n := mul_le_mul_of_nonneg_left hrn h_last_arg_2
      linarith
    have a0 : 0 ≤ h_param_2 * r + 1 := by have := mul_nonneg h_last_arg_2 hr; linarith
    have a3 : ρ * (h_param_2 * r + 1) ≤ (A + 2) * n * ((h_param_2 + 1) * n) :=
      mul_le_mul a1 a2 a0 (mul_nonneg (by linarith) quadratic_form_real_part_nonnegativity)
    calc C₁ * h * (M * (r' + 1)) * ρ * (h_param_2 * r + 1)
        = C₁ * (h * M * (r' + 1)) * (ρ * (h_param_2 * r + 1)) := by ring
      _ ≤ C₁ * (h * M * (r' + 1)) * ((A + 2) * n * ((h_param_2 + 1) * n)) :=
          mul_le_mul_of_nonneg_left a3 (mul_nonneg hC₁ hB)
      _ = C₁ * (A + 2) * (h_param_2 + 1) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h5 : h ≤ h * M * (r' + 1) * n ^ 2 := by
    have hn2 : 1 ≤ n ^ 2 := by nlinarith
    have hm1 : 1 ≤ M * (r' + 1) := one_le_mul_of_one_le_of_one_le hM (by linarith)
    calc h ≤ h * (M * (r' + 1) * n ^ 2) :=
          le_mul_of_one_le_right hh (one_le_mul_of_one_le_of_one_le hm1 hn2)
      _ = h * M * (r' + 1) * n ^ 2 := by ring
  have reduction_coordinate_height_dichotomy : C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2) ≤
      C₃ * (1 + K₁) * (h * M * (r' + 1) * N * n ^ 2) := by
    calc C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2)
        ≤ C₃ * h * (M * (r' + 1)) * N * ((1 + K₁) * n ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg (mul_nonneg (mul_nonneg nd_coeff_result hh) hMr) valuation_bound_submodule_2)
      _ = C₃ * (1 + K₁) * (h * M * (r' + 1) * N * n ^ 2) := by ring
  have hK : 0 ≤ (6 * A + 11 + h_param_2) + C₁ * (A + 2) * (h_param_2 + 1) + 2 + C₃ * (1 + K₁) := by
    have := mul_nonneg (mul_nonneg hC₁ (by linarith : (0 : ℝ) ≤ A + 2))
      (by linarith : (0 : ℝ) ≤ h_param_2 + 1)
    have := mul_nonneg nd_coeff_result (by linarith : (0 : ℝ) ≤ 1 + K₁)
    linarith
  have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left log_lead_exists hP) hK
  have e0 : h ≤ N * h := le_mul_of_one_le_left hh hN
  have e1 := mul_le_mul_of_nonneg_left h1 valuation_bound_submodule_2
  have e2 := mul_le_mul_of_nonneg_left h2 valuation_bound_submodule_2
  have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_left h3 valuation_bound_submodule_2
  have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_left h4 valuation_bound_submodule_2
  have bounded_height_and_index_main_implication := mul_le_mul_of_nonneg_left h5 valuation_bound_submodule_2
  linarith

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.complex_inequality_bound
