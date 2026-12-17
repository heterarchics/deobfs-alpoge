module

public import Proofs.lipschitz_sieve_bounds
public import Proofs.sieve_height_bound
public import Proofs.entropy_analytic_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
namespace polynomial_exponential_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

theorem cubic_bound_by {G x matrix_entrywise_analytic_analytic_matrix_implicit_function R T : ℝ} {c' : ℕ} (hT : 100 ≤ T) (eval_nonzero_3 : T ≤ x) (hG : T ≤ G)
    (h_key_result_3 : matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ x ^ 2) (hR : R ≤ 3 * x ^ 6) :
    (matrix_entrywise_analytic_analytic_matrix_implicit_function * G + R) + (matrix_entrywise_analytic_analytic_matrix_implicit_function * G + x ^ c') + T ^ 2 + 100 ≤ 8 * G * x ^ (c' + 6) := by
  have hx1 : 1 ≤ x := by linarith
  have wronskian_valuation_bounds : 1 ≤ G := by linarith
  have hy2 : x ^ 2 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have h_y_sq_add_six_ne_zero : x ^ 6 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hyc : x ^ c' ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hy1 : x ≤ x ^ (c' + 6) := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ c' + 6 by omega)
  have iterated_tower_bounds_3 : T ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) eval_nonzero_3 2
  have hy0 : 0 ≤ x ^ (c' + 6) := by positivity
  have h_y_property_3 : x ^ (c' + 6) ≤ G * x ^ (c' + 6) := le_mul_of_one_le_left hy0 wronskian_valuation_bounds
  have scaled_bound_2 : matrix_entrywise_analytic_analytic_matrix_implicit_function * G ≤ x ^ (c' + 6) * G := mul_le_mul_of_nonneg_right (h_key_result_3.trans hy2) (by linarith)
  nlinarith

theorem polynomial_bound_simplified {x Q R T : ℝ} {c' : ℕ} (hT : 100 ≤ T) (eval_nonzero_3 : T ≤ x) (hQ : Q ≤ x ^ 6)
    (hR : R ≤ 3 * x ^ 6) : (Q + 1 + R) + x ^ c' + T + 100 ≤ 8 * x ^ (c' + 6) := by
  have hx1 : 1 ≤ x := by linarith
  have h_y_sq_add_six_ne_zero : x ^ 6 ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hyc : x ^ c' ≤ x ^ (c' + 6) := pow_le_pow_right₀ hx1 (by omega)
  have hy1 : x ≤ x ^ (c' + 6) := by simpa using pow_le_pow_right₀ hx1 (show 1 ≤ c' + 6 by omega)
  linarith

theorem power_bound_k_plus_two {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 61) : (k : ℝ) + 2 ≤ T ^ 62 := by
  have analytic_approx_3 : 1 ≤ T := by linarith
  have h_q_pow_le_t_2 : T ≤ T ^ 61 := by simpa using pow_le_pow_right₀ analytic_approx_3 (show 1 ≤ 61 by norm_num)
  calc (k : ℝ) + 2 ≤ 2 * T ^ 61 := by linarith
    _ ≤ T * T ^ 61 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = T ^ 62 := by ring

theorem fractional_expression_bound {T Λ : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 61) (hΛ : T ^ 190 ≤ Λ) :
    (k + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 50 := by
  have analytic_approx_3 : 1 ≤ T := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have h_ceil_bound := power_bound_k_plus_two hT hk
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h1 : ((k : ℝ) + 2) * (T ^ 190)⁻¹ ≤ 1 / 100 := by
    have h_t_pow_bound_3 : 100 ≤ T ^ 128 := hT.trans (by simpa using pow_le_pow_right₀ analytic_approx_3 (show 1 ≤ 128 by norm_num))
    calc ((k : ℝ) + 2) * (T ^ 190)⁻¹ ≤ T ^ 62 * (T ^ 190)⁻¹ :=
          mul_le_mul_of_nonneg_right h_ceil_bound (by positivity)
      _ = (T ^ 128)⁻¹ := by field_simp
      _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_t_pow_bound_3
  have h2 : ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 100 := by
    have from_membership : (k : ℝ) + 1 ≤ T ^ 62 := by linarith
    have iterated_tower_bounds_3 : T ^ 2 + 1 ≤ 2 * T ^ 2 := by nlinarith
    have hnum : ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1)) ≤ 8 * T ^ 188 := by
      calc ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1))
          ≤ T ^ 62 * (4 * (T ^ 62) ^ 2 * (2 * T ^ 2)) := by gcongr
        _ = 8 * T ^ 188 := by ring
    have t_pow_800_bound : 800 * T ^ 188 ≤ T ^ 190 := by
      have : (800 : ℝ) ≤ T ^ 2 := by nlinarith
      calc 800 * T ^ 188 ≤ T ^ 2 * T ^ 188 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = T ^ 190 := by ring
    rw [← mul_div_assoc, div_le_iff₀ h_norm_nonzero]
    linarith
  calc ((k : ℝ) + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ)
      = ((k : ℝ) + 2) * (T ^ 190)⁻¹ + ((k : ℝ) + 2) * (4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) := by ring
    _ ≤ 1 / 50 := by linarith

theorem main_parametric_bound {T β G e Λ matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ} {c' c k R₀ : ℕ} (hT : 100 ≤ T) (hc : 100 * c' + 100000 ≤ c) (b_comp_c_le_one : 1 ≤ c')
    (hβ : T ^ c ≤ β) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (subordinate_pair : T ≤ G) (term_ewgtxn : (G / e) ^ 20 ≤ Λ) (upper_bound_le_iter : (β * T) ^ c ≤ Λ)
    (h_sup_nonneg : 0 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function) (h_key_result_3 : matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ β * T ^ 2) (hk : (k : ℝ) ≤ T ^ 61) (hR₀ : (R₀ : ℝ) ≤ 3 * β * T ^ 6) :
    ((k + 2) * ((matrix_entrywise_analytic_analytic_matrix_implicit_function * G + R₀) + (matrix_entrywise_analytic_analytic_matrix_implicit_function * G + (β * T) ^ c') + T ^ 2 + 100)) ^ 10 ≤ Λ ∧
    ((k + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 80 ≤ Λ ∧
    1 / 10 + (k + 1) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 2 ∧
    (k + 2) * ((T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ) ≤ 1 / 2 := by
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have h_continuous_4 : 1 ≤ T ^ c := one_le_pow₀ analytic_approx_3
  have one_le_exp_beta : 1 ≤ β := h_continuous_4.trans hβ
  have eval_nonzero_3 : T ≤ β * T := le_mul_of_one_le_left (by linarith) one_le_exp_beta
  have hx1 : 1 ≤ β * T := by linarith
  have lambda_le_bound : (β * T) ^ 190 ≤ Λ := (pow_le_pow_right₀ hx1 (by omega)).trans upper_bound_le_iter
  have h_trivial_implies_inclusion : T ^ 190 ≤ Λ := (pow_le_pow_left₀ (by linarith) eval_nonzero_3 190).trans lambda_le_bound
  have h_norm_nonzero : 0 ≤ Λ := le_trans (by positivity) h_trivial_implies_inclusion
  have he1 : e ≤ 1 := he.trans (inv_le_one_of_one_le₀ h_continuous_4)
  have h_min_spec : 0 ≤ G := by linarith
  have const_fn_bound : G ≤ G / e := le_div_self h_min_spec he0 he1
  have h_ceil_bound := power_bound_k_plus_two hT hk
  have h_k2_le_lo : (k : ℝ) + 2 ≤ (β * T) ^ 62 := h_ceil_bound.trans (pow_le_pow_left₀ (by linarith) eval_nonzero_3 62)
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_norm_sq : β ≤ β ^ 2 := by nlinarith
  have h_beta_le_pow_six : β ≤ β ^ 6 := by simpa using pow_le_pow_right₀ one_le_exp_beta (show 1 ≤ 6 by norm_num)
  have h_beta_pow_le : β ^ 2 ≤ β ^ 6 := pow_le_pow_right₀ one_le_exp_beta (by norm_num)
  have iterated_tower_bounds_3 : (0 : ℝ) ≤ T ^ 2 := by positivity
  have valuation_power_ratio : (0 : ℝ) ≤ T ^ 6 := by positivity
  have h_complexity_bound : matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ (β * T) ^ 2 := by
    rw [mul_pow]; exact h_key_result_3.trans (mul_le_mul_of_nonneg_right h_norm_sq iterated_tower_bounds_3)
  have h_config_exists : (R₀ : ℝ) ≤ 3 * (β * T) ^ 6 := by
    rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_right h_beta_le_pow_six valuation_power_ratio]
  have hQx : (β * T ^ 2) ^ 2 * T ^ 2 ≤ (β * T) ^ 6 := by
    have : (β * T ^ 2) ^ 2 * T ^ 2 = β ^ 2 * T ^ 6 := by ring
    rw [this, mul_pow]; exact mul_le_mul_of_nonneg_right h_beta_pow_le valuation_power_ratio
  have h_x_le_pow8 : (8 : ℝ) ≤ β * T := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hS := cubic_bound_by (c' := c') hT eval_nonzero_3 subordinate_pair h_complexity_bound h_config_exists
    have h_poly_coeff_nonneg : 0 ≤ ((k : ℝ) + 2) * ((matrix_entrywise_analytic_analytic_matrix_implicit_function * G + R₀) + (matrix_entrywise_analytic_analytic_matrix_implicit_function * G + (β * T) ^ c') + T ^ 2 + 100) := by positivity
    have hA : ((k : ℝ) + 2) * ((matrix_entrywise_analytic_analytic_matrix_implicit_function * G + R₀) + (matrix_entrywise_analytic_analytic_matrix_implicit_function * G + (β * T) ^ c') + T ^ 2 + 100) ≤
        G * (β * T) ^ (c' + 69) := by
      calc ((k : ℝ) + 2) * ((matrix_entrywise_analytic_analytic_matrix_implicit_function * G + R₀) + (matrix_entrywise_analytic_analytic_matrix_implicit_function * G + (β * T) ^ c') + T ^ 2 + 100)
          ≤ (β * T) ^ 62 * (8 * G * (β * T) ^ (c' + 6)) := by gcongr
        _ = G * (8 * (β * T) ^ (c' + 68)) := by ring
        _ ≤ G * ((β * T) * (β * T) ^ (c' + 68)) := by gcongr
        _ = G * (β * T) ^ (c' + 69) := by ring
    have a1_ne_zero := pow_le_pow_left₀ h_poly_coeff_nonneg hA 10
    have hsq : ((G * (β * T) ^ (c' + 69)) ^ 10) ^ 2 ≤ Λ ^ 2 := by
      calc ((G * (β * T) ^ (c' + 69)) ^ 10) ^ 2 = G ^ 20 * (β * T) ^ (20 * (c' + 69)) := by ring
        _ ≤ (G / e) ^ 20 * (β * T) ^ c :=
          mul_le_mul (pow_le_pow_left₀ h_min_spec const_fn_bound 20) (pow_le_pow_right₀ hx1 (by omega)) (by positivity)
            (by positivity)
        _ ≤ Λ * Λ := mul_le_mul term_ewgtxn upper_bound_le_iter (by positivity) h_norm_nonzero
        _ = Λ ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero h_norm_nonzero ((pow_le_pow_left₀ (by positivity) a1_ne_zero 2).trans hsq)
  · have hS := polynomial_bound_simplified (c' := c') hT eval_nonzero_3 hQx h_config_exists
    have hB0 : 0 ≤ ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) := by positivity
    have hB : ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100) ≤
        (β * T) ^ (c' + 69) := by
      calc ((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)
          ≤ (β * T) ^ 62 * (8 * (β * T) ^ (c' + 6)) := by gcongr
        _ = 8 * (β * T) ^ (c' + 68) := by ring
        _ ≤ (β * T) * (β * T) ^ (c' + 68) := by gcongr
        _ = (β * T) ^ (c' + 69) := by ring
    calc (((k : ℝ) + 2) * (((β * T ^ 2) ^ 2 * T ^ 2 + 1 + R₀) + (β * T) ^ c' + T + 100)) ^ 80
        ≤ ((β * T) ^ (c' + 69)) ^ 80 := pow_le_pow_left₀ hB0 hB 80
      _ = (β * T) ^ (80 * (c' + 69)) := by ring
      _ ≤ (β * T) ^ c := pow_le_pow_right₀ hx1 (by omega)
      _ ≤ Λ := upper_bound_le_iter
  · have h := fractional_expression_bound hT hk h_trivial_implies_inclusion
    have hε0 : 0 ≤ (T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (T ^ 2 + 1) / Λ := by positivity
    nlinarith
  · have h := fractional_expression_bound hT hk h_trivial_implies_inclusion
    linarith


theorem sqrt_inv_even_power {T : ℝ} (hT : 0 < T) (n : ℕ) : Real.sqrt ((T ^ (2 * n))⁻¹) = (T ^ n)⁻¹ := by
  rw [pow_mul', ← inv_pow, Real.sqrt_sq (by positivity)]

theorem inv_power_antitone {T : ℝ} (hT : 1 ≤ T) {m n : ℕ} (hmn : m ≤ n) : (T ^ n)⁻¹ ≤ (T ^ m)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ hT hmn)

theorem small_tau_bound {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ (T ^ 600)⁻¹) :
    mutual_info_fano_fintype x (3 * T ^ 2) ≤ (T ^ 122)⁻¹ := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx_3 : 1 ≤ T := by linarith
  have hx1 : x < 1 := hx.trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num)))
  have hsq : Real.sqrt x ≤ (T ^ 300)⁻¹ := by
    rw [← sqrt_inv_even_power valuation_subring_integral 300]
    exact Real.sqrt_le_sqrt hx
  have hH := analytic_bounds_and_entropy.binEntropy_upper_bound hx0 hx1
  have h1 : x * (3 * T ^ 2) ≤ 3 * (T ^ 598)⁻¹ := by
    calc x * (3 * T ^ 2) ≤ (T ^ 600)⁻¹ * (3 * T ^ 2) := by gcongr
      _ = 3 * (T ^ 598)⁻¹ := by field_simp
  have h_pow_lower : (T ^ 600)⁻¹ ≤ (T ^ 300)⁻¹ := inv_power_antitone analytic_approx_3 (by norm_num)
  have h_inv_antitone : (T ^ 598)⁻¹ ≤ (T ^ 300)⁻¹ := inv_power_antitone analytic_approx_3 (by norm_num)
  have exp_t_lower_bound : 6 * (T ^ 300)⁻¹ ≤ (T ^ 244)⁻¹ := by
    have h_t_pow_bound : (6 : ℝ) ≤ T ^ 56 := by
      have : (100 : ℝ) ≤ T ^ 56 := le_trans hT (by simpa using pow_le_pow_right₀ analytic_approx_3 (by norm_num : 1 ≤ 56))
      linarith
    have : T ^ 300 = T ^ 244 * T ^ 56 := by ring
    rw [this, mul_inv, ← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ (by positivity)]
    · calc 6 * (T ^ 244)⁻¹ ≤ T ^ 56 * (T ^ 244)⁻¹ := by gcongr
        _ = (T ^ 244)⁻¹ * T ^ 56 := by ring
  have hS : Real.binEntropy x + x * (3 * T ^ 2) ≤ (T ^ 244)⁻¹ := by linarith
  unfold mutual_info_fano_fintype
  rw [← sqrt_inv_even_power valuation_subring_integral 122]
  exact Real.sqrt_le_sqrt hS

theorem mul_inv_power_le_inv {T c : ℝ} (hT : 0 < T) {m n : ℕ} (hc : c ≤ T ^ n) :
    c * (T ^ (m + n))⁻¹ ≤ (T ^ m)⁻¹ := by
  have h1 : c * (T ^ n)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hc
  rw [pow_add, mul_inv]
  calc c * ((T ^ m)⁻¹ * (T ^ n)⁻¹) = (T ^ m)⁻¹ * (c * (T ^ n)⁻¹) := by ring
    _ ≤ (T ^ m)⁻¹ * 1 := by gcongr
    _ = (T ^ m)⁻¹ := mul_one _

theorem power_bound_cs {T c : ℝ} (hT : 0 ≤ T) {m n : ℕ} (hc : c ≤ T ^ n) : c * T ^ m ≤ T ^ (n + m) := by
  rw [pow_add]; exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem bound_by_large_power {T c : ℝ} (hT : 100 ≤ T) {n m : ℕ} (hc : c ≤ 100 ^ n) (hnm : n ≤ m) : c ≤ T ^ m :=
  (hc.trans (pow_le_pow_left₀ (by norm_num) hT n)).trans (pow_le_pow_right₀ (by linarith) hnm)

theorem error_bound_expression_two_bounds {T β tau_val : ℝ} {card k : ℕ} (hT : 100 ≤ T) (hβ : T ^ 1000 ≤ β) (hk : (k : ℝ) ≤ T ^ 61)
    (hcard : (card : ℝ) ≤ T) (h_nonneg_24 : 0 ≤ tau_val) (tau_le_bound : tau_val ≤ (T ^ 900)⁻¹) :
    error_bound_expression_additive_combinatorics_sieve (β * T ^ 2) T tau_val (β * (T ^ 190)⁻¹) card k ≤ β ^ 2 * T ^ 30 ∧ 8 * card * tau_val ≤ 1 / 2 := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx_3 : 1 ≤ T := by linarith
  have one_le_exp_beta : 1 ≤ β := le_trans (one_le_pow₀ analytic_approx_3) hβ
  have beta_ne_zero : 0 < β := by linarith
  have hx0 : 0 ≤ 8 * (card : ℝ) * tau_val := by positivity
  have h_x_le_pow8 : 8 * (card : ℝ) * tau_val ≤ 8 * (T ^ 899)⁻¹ := by
    calc 8 * (card : ℝ) * tau_val ≤ 8 * T * (T ^ 900)⁻¹ := by gcongr
      _ = 8 * (T ^ 899)⁻¹ := by
        rw [show T ^ 900 = T * T ^ 899 by ring, mul_inv];      field_simp
  have z_sub_x_ne_zero : 8 * (T ^ 899)⁻¹ ≤ (T ^ 600)⁻¹ :=
    mul_inv_power_le_inv (m := 600) (n := 299) valuation_subring_integral (bound_by_large_power (n := 1) hT (by norm_num) (by norm_num))
  have hx : 8 * (card : ℝ) * tau_val ≤ (T ^ 600)⁻¹ := h_x_le_pow8.trans z_sub_x_ne_zero
  refine ⟨?_, ?_⟩
  · have hF := small_tau_bound hT hx0 hx
    have transition_matrix_existence : (0 : ℝ) ≤ k := by positivity
    have transfer_prop_a : (k : ℝ) ^ 2 ≤ T ^ 122 := by
      calc (k : ℝ) ^ 2 ≤ (T ^ 61) ^ 2 := by gcongr
        _ = T ^ 122 := by ring
    have h_norm_ne_zero : (k : ℝ) ^ 2 * mutual_info_fano_fintype (8 * (card : ℝ) * tau_val) (3 * T ^ 2) ≤ 1 := by
      calc (k : ℝ) ^ 2 * mutual_info_fano_fintype (8 * (card : ℝ) * tau_val) (3 * T ^ 2) ≤ T ^ 122 * (T ^ 122)⁻¹ := by
            gcongr; exact Real.sqrt_nonneg _
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have hb2 : 0 ≤ β ^ 2 := by positivity
    have t1 : 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * mutual_info_fano_fintype (8 * (card : ℝ) * tau_val) (3 * T ^ 2)) ≤
        β ^ 2 * T ^ 29 := by
      have hc : (2 * 10 ^ 4 : ℝ) * T ^ 8 ≤ T ^ 29 :=
        power_bound_cs (m := 8) (n := 21) valuation_subring_integral.le (bound_by_large_power (n := 3) hT (by norm_num) (by norm_num))
      calc 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * mutual_info_fano_fintype (8 * (card : ℝ) * tau_val) (3 * T ^ 2))
          ≤ 10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * 2 := by gcongr; linarith
        _ = β ^ 2 * ((2 * 10 ^ 4) * T ^ 8) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr
    have h_poly_bound_10 : 100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T ≤ β ^ 2 * T ^ 29 := by
      have hc : 100 * T ^ 125 ≤ T ^ 190 := power_bound_cs (m := 125) (n := 65) valuation_subring_integral.le (bound_by_large_power (n := 1) hT (by norm_num) (by norm_num))
      have hc' : 100 * T ^ 125 * (T ^ 190)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hc
      have hundred_q_pow_le : (1 : ℝ) ≤ T ^ 29 := one_le_pow₀ analytic_approx_3
      calc 100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T
          = β ^ 2 * (100 * (k : ℝ) ^ 2 * T ^ 3 * (T ^ 190)⁻¹) := by ring
        _ ≤ β ^ 2 * (100 * T ^ 122 * T ^ 3 * (T ^ 190)⁻¹) := by gcongr
        _ = β ^ 2 * (100 * T ^ 125 * (T ^ 190)⁻¹) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr; linarith
    have cubic_bound_inequality : 300 * (k : ℝ) ^ 2 * β * T ^ 3 ≤ β ^ 2 * T ^ 29 := by
      have hc : 300 * T ^ 96 ≤ T ^ 98 := power_bound_cs (m := 96) (n := 2) valuation_subring_integral.le (bound_by_large_power (n := 2) hT (by norm_num) (by norm_num))
      have h_pow_le_pow_38 : T ^ 98 ≤ β := le_trans (pow_le_pow_right₀ analytic_approx_3 (by norm_num)) hβ
      have norm_inv_two_complex_le_one : 300 * T ^ 125 ≤ β * T ^ 29 := by
        calc 300 * T ^ 125 = (300 * T ^ 96) * T ^ 29 := by ring
          _ ≤ β * T ^ 29 := by gcongr; linarith
      calc 300 * (k : ℝ) ^ 2 * β * T ^ 3 ≤ 300 * T ^ 122 * β * T ^ 3 := by gcongr
        _ = β * (300 * T ^ 125) := by ring
        _ ≤ β * (β * T ^ 29) := by gcongr
        _ = β ^ 2 * T ^ 29 := by ring
    have sum_bounded_by_next_growth : 10 * (β * T ^ 2) ^ 2 * T ≤ β ^ 2 * T ^ 29 := by
      have hc : (10 : ℝ) * T ^ 5 ≤ T ^ 29 := power_bound_cs (m := 5) (n := 24) valuation_subring_integral.le (bound_by_large_power (n := 1) hT (by norm_num) (by norm_num))
      calc 10 * (β * T ^ 2) ^ 2 * T = β ^ 2 * (10 * T ^ 5) := by ring
        _ ≤ β ^ 2 * T ^ 29 := by gcongr
    have opaque_implication_3 : (1 : ℝ) ≤ β ^ 2 * T ^ 29 := by
      have : (1 : ℝ) ≤ β ^ 2 := one_le_pow₀ one_le_exp_beta
      have hundred_q_pow_le : (1 : ℝ) ≤ T ^ 29 := one_le_pow₀ analytic_approx_3
      nlinarith
    have implies_four_properties : 5 * (β ^ 2 * T ^ 29) ≤ β ^ 2 * T ^ 30 := by
      have hc : (5 : ℝ) * T ^ 29 ≤ T ^ 30 := power_bound_cs (m := 29) (n := 1) valuation_subring_integral.le (by simp; linarith)
      calc 5 * (β ^ 2 * T ^ 29) = β ^ 2 * (5 * T ^ 29) := by ring
        _ ≤ β ^ 2 * T ^ 30 := by gcongr
    have key : error_bound_expression_additive_combinatorics_sieve (β * T ^ 2) T tau_val (β * (T ^ 190)⁻¹) card k =
        10 ^ 4 * (β * T ^ 2) ^ 2 * T ^ 4 * (1 + (k : ℝ) ^ 2 * mutual_info_fano_fintype (8 * (card : ℝ) * tau_val) (3 * T ^ 2)) +
        100 * (k : ℝ) ^ 2 * (β * (T ^ 190)⁻¹) * (β * T ^ 2) * T + 300 * (k : ℝ) ^ 2 * β * T ^ 3 +
        10 * (β * T ^ 2) ^ 2 * T + 1 := by
      unfold error_bound_expression_additive_combinatorics_sieve error_term_bound_additive_combinatorics_sieve; ring
    rw [key]; linarith
  · have h1 : (T ^ 600)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      exact bound_by_large_power (n := 1) hT (by norm_num) (by norm_num)
    linarith

theorem ratio_small_bound {T e τ algebraic_closure_Q_in_C exists_le_A_k_R k q : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 100000 ≤ c) (he0 : 0 < e)
    (he : e ≤ (T ^ c)⁻¹) (hτ : τ ≤ (e / T) ^ 4) (transition_matrix_existence : 0 ≤ k) (hk : k ≤ T ^ 61) (zero_character_bounded_denominator : 0 ≤ q) (hq : q ≤ T)
    (hQb : 0 < algebraic_closure_Q_in_C) (h_sign_map : algebraic_closure_Q_in_C * T ^ c ≤ exists_le_A_k_R) : τ / 4 + (k + 2 + q) * algebraic_closure_Q_in_C / exists_le_A_k_R ≤ (T ^ 900)⁻¹ := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx_3 : 1 ≤ T := by linarith
  have h_continuous_4 : (T ^ c)⁻¹ ≤ (T ^ 1000)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx_3 (by omega))
  have h_weight_bound_12 : (T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx_3)
  have he1 : e ≤ 1 := he.trans h_weight_bound_12
  have h_ramification_tower : e / T ≤ e := div_le_self he0.le analytic_approx_3
  have h_ratio_nonneg_3 : 0 ≤ e / T := by positivity
  have obtain_result : τ ≤ e := by
    calc τ ≤ (e / T) ^ 4 := hτ
      _ ≤ (e / T) ^ 1 := pow_le_pow_of_le_one h_ratio_nonneg_3 (h_ramification_tower.trans he1) (by norm_num)
      _ = e / T := pow_one _
      _ ≤ e := h_ramification_tower
  have hP : 0 < T ^ c := by positivity
  have valuation_bound_submodule_2 : 0 < exists_le_A_k_R := lt_of_lt_of_le (by positivity) h_sign_map
  have h2 : (k + 2 + q) * algebraic_closure_Q_in_C / exists_le_A_k_R ≤ (k + 2 + q) * (T ^ c)⁻¹ := by
    rw [div_le_iff₀ valuation_bound_submodule_2]
    calc (k + 2 + q) * algebraic_closure_Q_in_C = (k + 2 + q) * (T ^ c)⁻¹ * (algebraic_closure_Q_in_C * T ^ c) := by field_simp
      _ ≤ (k + 2 + q) * (T ^ c)⁻¹ * exists_le_A_k_R := by gcongr
  have k_at_least_three : k + 2 + q ≤ 3 * T ^ 61 := by
    have : T ≤ T ^ 61 := by simpa using pow_le_pow_right₀ analytic_approx_3 (by norm_num : 1 ≤ 61)
    linarith
  have h4 : 4 * T ^ 61 ≤ T ^ 100 := by
    have := power_bound_cs (m := 61) (n := 39) valuation_subring_integral.le (bound_by_large_power (c := 4) (n := 1) hT (by norm_num) (by norm_num))
    simpa using this
  have h_finrank_bound_6 : (T ^ 1000)⁻¹ = (T ^ 900)⁻¹ * (T ^ 100)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  have hfin : 4 * T ^ 61 * (T ^ 1000)⁻¹ ≤ (T ^ 900)⁻¹ := by
    rw [h_finrank_bound_6]
    calc 4 * T ^ 61 * ((T ^ 900)⁻¹ * (T ^ 100)⁻¹) = (T ^ 900)⁻¹ * (4 * T ^ 61 * (T ^ 100)⁻¹) := by ring
      _ ≤ (T ^ 900)⁻¹ * 1 := by
        gcongr
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h4
      _ = (T ^ 900)⁻¹ := mul_one _
  have one_le_pow_t : 1 ≤ T ^ 61 := one_le_pow₀ analytic_approx_3
  have hI : 0 ≤ (T ^ 1000)⁻¹ := by positivity
  calc τ / 4 + (k + 2 + q) * algebraic_closure_Q_in_C / exists_le_A_k_R ≤ (T ^ 1000)⁻¹ + 3 * T ^ 61 * (T ^ 1000)⁻¹ := by
        have a1 : τ / 4 ≤ (T ^ 1000)⁻¹ := by linarith [obtain_result.trans (he.trans h_continuous_4)]
        have a2 : (k + 2 + q) * (T ^ c)⁻¹ ≤ 3 * T ^ 61 * (T ^ 1000)⁻¹ := by
          gcongr
        linarith
    _ ≤ 4 * T ^ 61 * (T ^ 1000)⁻¹ := by nlinarith
    _ ≤ (T ^ 900)⁻¹ := hfin

end polynomial_exponential_bounds
end additive_combinatorics_sieve
