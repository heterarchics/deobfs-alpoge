module

public import Proofs.matrix_step_choice_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.Choice
open cone_bound_implication_chain sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)

variable {k : natural_params_struct} {scaled_product_le_c_m_sq_c_le_one : extended_params_struct} {P : large_params_struct} {g : guide_parameters} (h : Choice k scaled_product_le_c_m_sq_c_le_one P g)
include h

theorem C0_at_least_one : 1 ≤ P.C₀ := h.power_2.C₀.lo.valuation_above_m0
theorem C0prime_lower_bound : 32 * (scaled_product_le_c_m_sq_c_le_one.x + 1 + 1) * (P.C₀ + scaled_product_le_c_m_sq_c_le_one.β) ≤ P.C₀' := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem n0_cubed_le_n : scaled_product_le_c_m_sq_c_le_one.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem delta_le_v0_times_2T : P.Δ ≤ P.v₀ * 2 ^ P.T := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem choice_dimension_positive : 0 < P.n := h.power_2.n.lo.valuation_above_m0
theorem n_le_T_choice_cardinality_bounds_2 : P.n ≤ P.T := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem C_h_le_C0_v0_2T : 256 * scaled_product_le_c_m_sq_c_le_one.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem C_squared_le_C0 : 512 * scaled_product_le_c_m_sq_c_le_one.C ^ 2 ≤ P.C₀ := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem C0prime_lower_bound_refined : 256 * scaled_product_le_c_m_sq_c_le_one.C ^ 2 * (scaled_product_le_c_m_sq_c_le_one.x + 2) * (P.C₀ + scaled_product_le_c_m_sq_c_le_one.β) ≤ P.C₀' := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem sum_times_n_le_D : (P.C₀ + P.C₀' + scaled_product_le_c_m_sq_c_le_one.β) * P.n ≤ P.D := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem threeT_pow_C2_le_2l : (P.T + P.T + P.T) ^ scaled_product_le_c_m_sq_c_le_one.C₂ ≤ 2 ^ (P.l + 1) := le_of_log_le_log (h.triple_T_in.pow _) (.log_level_pow_two _) (by rw [h.lin.l]; omega)
theorem card_times_2l_le_v : (card P.W_x_T_l * card (P.instance_problem_instance_parameters_3 k) + (P.π + (P.quadratic_fourier_condition + (P.option_eval_logheight * 2 + P.semiconj_map)))) * 2 ^ (P.l + 1) ≤ P.v := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem exp_3T4_C2_le_v : 2 ^ (3 * P.T / 4 + scaled_product_le_c_m_sq_c_le_one.C₂) * 2 ^ (P.l + 1) ≤ P.v := by
  have := h.sc.bounds_on_k_function_and_log_inequality
  exact le_of_log_le_log ((le_pow_two.log_level_pow_two _).mul (.log_level_pow_two _)) h.power_2.v.lo (by eval_at_s_eq_eval_at_t_plus_offset h)
theorem C2_v0_le_v : scaled_product_le_c_m_sq_c_le_one.C₂ * P.v₀ ≤ P.v := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem C2_v_le_2T : scaled_product_le_c_m_sq_c_le_one.C₂ * P.v ≤ 2 ^ P.T := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem triple_T_pow_c2_le : (P.T + P.T + P.T) ^ scaled_product_le_c_m_sq_c_le_one.C₂ ≤ P.sum_problem_instance_parameters k := le_of_log_le_log (h.triple_T_in.pow _) strictly_upper_triangular_weight_bound (by rw [h.lin.l]; omega)
theorem w0_plus_times_le_v : (P.W₀ + P.weight_bracket_coefficients) * P.sum_problem_instance_parameters k ≤ P.v := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem pow_exp_3T_over4_plus_C2_times_le_v : 2 ^ (3 * P.T / 4 + scaled_product_le_c_m_sq_c_le_one.C₂) * P.sum_problem_instance_parameters k ≤ P.v := by
  have := h.sc.bounds_on_k_function_and_log_inequality
  exact le_of_log_le_log ((le_pow_two.log_level_pow_two _).mul h.choice_bound_k_choice_cardinality_bounds_5) h.power_2.v.lo (by eval_at_s_eq_eval_at_t_plus_offset h)
theorem le_T_choice_cardinality_bounds : P.ceil_t_pow ≤ P.T := by eval_at_s_eq_eval_at_t_plus_offset h
theorem sq_le_z_pow_eprime : P.ceil_t_pow ^ 2 ≤ P.z ^ scaled_product_le_c_m_sq_c_le_one.e' := le_of_log_le_log (h.power_2.ceil_t_pow.up.pow _) (h.power_2.z.lo.pow _) h.sc.τ
theorem C3_le_z_choice_cardinality_bounds_2 : scaled_product_le_c_m_sq_c_le_one.C₃ ≤ P.z := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem log2T_plus2_pow_C3_le_lam_choice_cardinality_bounds_2 : (Nat.log 2 P.T + 2) ^ scaled_product_le_c_m_sq_c_le_one.C₃ ≤ P.lam := le_of_log_le_log (h.log_T_plus_two_in.pow _) h.power_2.lam.lo h.sc.ζ
theorem C3_times_n_plus_log2T_sq_le_kt : scaled_product_le_c_m_sq_c_le_one.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem W3_pow_2_times_plus1_le_v : P.W₃ * 2 ^ (2 * P.ceil_t_pow) * (P.ceil_t_pow + 1) ≤ P.v := by
  have := h.sc.w₃
  exact le_of_log_le_log ((h.power_2.W₃.up.mul (.log_level_pow_two _)).mul (h.power_2.ceil_t_pow.up.add .one_2)) h.power_2.v.lo (by eval_at_s_eq_eval_at_t_plus_offset h)
theorem pow_exp_T_half_plus_2_plus_kt_times_T_pow_C3_le_v : 2 ^ (P.T / 2 + 2 * P.ceil_t_pow + P.kt) * P.T ^ scaled_product_le_c_m_sq_c_le_one.C₃ ≤ P.v := by
  have := h.sc.bounds_on_k_function_and_log_inequality
  have := h.sc.kt
  exact le_of_log_le_log ((le_pow_two.log_level_pow_two _).mul ((h.triple_T_in.weight_dominate (by omega)).pow _)) h.power_2.v.lo (by eval_at_s_eq_eval_at_t_plus_offset h)
theorem C3_times_v0_le_v : scaled_product_le_c_m_sq_c_le_one.C₃ * P.v₀ ≤ P.v := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem z_sq_times_lam_times_v_le_2_pow_T : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem two_le_2 : 2 ≤ P.ceil_t_pow := by eval_at_s_eq_eval_at_t_plus_offset h

end entropy_decomposition_determinant.circuit_complexity_encoding.Choice
