module

public import Proofs.matrix_step_choice_bounds

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.Choice
open cone_bound_implication_chain sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)

variable {k : natural_params_struct} {pair_four_eq_neg : extended_params_struct} {P : automorphic_data_axioms} {g : guide_parameters} (h : Choice k pair_four_eq_neg P g)
include h

theorem C0_at_least_one : 1 ≤ P.C₀ := h.power_sum_product_bound.C₀.lo.to_nat_primrec
theorem C0prime_lower_bound : 32 * (pair_four_eq_neg.x + 1 + 1) * (P.C₀ + pair_four_eq_neg.β) ≤ P.C₀' := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem n0_cubed_le_n : pair_four_eq_neg.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem delta_le_v0_times_2T : P.Δ ≤ P.v₀ * 2 ^ P.T := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem galois_height_bound_chain : 0 < P.n := h.power_sum_product_bound.n.lo.to_nat_primrec
theorem n_le_T_choice_cardinality_bounds_2 : P.n ≤ P.T := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem C_h_le_C0_v0_2T : 256 * pair_four_eq_neg.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem C_squared_le_C0 : 512 * pair_four_eq_neg.C ^ 2 ≤ P.C₀ := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem C0prime_lower_bound_refined : 256 * pair_four_eq_neg.C ^ 2 * (pair_four_eq_neg.x + 2) * (P.C₀ + pair_four_eq_neg.β) ≤ P.C₀' := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem sum_times_n_le_D : (P.C₀ + P.C₀' + pair_four_eq_neg.β) * P.n ≤ P.D := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem threeT_pow_C2_le_2l : (P.T + P.T + P.T) ^ pair_four_eq_neg.C₂ ≤ 2 ^ (P.l + 1) := le_of_log_le_log (h.triple_T_in.pow _) (.two_pow_le_T _) (by rw [h.lin.l]; omega)
theorem card_times_2l_le_v : (card P.W_x_T_l * card (P.instance_problem_instance_parameters_3 k) + (P.π + (P.quadratic_fourier_condition + (P.poly_roots_set * 2 + P.hermitian_bilinear_form_pure)))) * 2 ^ (P.l + 1) ≤ P.v := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem exp_3T4_C2_le_v : 2 ^ (3 * P.T / 4 + pair_four_eq_neg.C₂) * 2 ^ (P.l + 1) ≤ P.v := by
  have := h.sc.residue_subfield
  exact le_of_log_le_log ((le_pow_two.two_pow_le_T _).mul (.two_pow_le_T _)) h.power_sum_product_bound.v.lo (by eval_at_s_eq_eval_at_t_plus_offset h)
theorem C2_v0_le_v : pair_four_eq_neg.C₂ * P.v₀ ≤ P.v := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem C2_v_le_2T : pair_four_eq_neg.C₂ * P.v ≤ 2 ^ P.T := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem triple_T_pow_c2_le : (P.T + P.T + P.T) ^ pair_four_eq_neg.C₂ ≤ P.sum_problem_instance_parameters k := le_of_log_le_log (h.triple_T_in.pow _) strictly_upper_triangular_weight_bound (by rw [h.lin.l]; omega)
theorem w0_plus_times_le_v : (P.W₀ + P.witness_structure_algebraic_independence_closure) * P.sum_problem_instance_parameters k ≤ P.v := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem pow_exp_3T_over4_plus_C2_times_le_v : 2 ^ (3 * P.T / 4 + pair_four_eq_neg.C₂) * P.sum_problem_instance_parameters k ≤ P.v := by
  have := h.sc.residue_subfield
  exact le_of_log_le_log ((le_pow_two.two_pow_le_T _).mul h.choice_bound_k_choice_cardinality_bounds_5) h.power_sum_product_bound.v.lo (by eval_at_s_eq_eval_at_t_plus_offset h)
theorem le_T_choice_cardinality_bounds : P.ceil_t_pow ≤ P.T := by eval_at_s_eq_eval_at_t_plus_offset h
theorem sq_le_z_pow_eprime : P.ceil_t_pow ^ 2 ≤ P.z ^ pair_four_eq_neg.e' := le_of_log_le_log (h.power_sum_product_bound.ceil_t_pow.up.pow _) (h.power_sum_product_bound.z.lo.pow _) h.sc.τ
theorem C3_le_z_choice_cardinality_bounds_2 : pair_four_eq_neg.C₃ ≤ P.z := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem log2T_plus2_pow_C3_le_lam_choice_cardinality_bounds_2 : (Nat.log 2 P.T + 2) ^ pair_four_eq_neg.C₃ ≤ P.lam := le_of_log_le_log (h.log_T_plus_two_in.pow _) h.power_sum_product_bound.lam.lo h.sc.ζ
theorem C3_times_n_plus_log2T_sq_le_kt : pair_four_eq_neg.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem W3_pow_2_times_plus1_le_v : P.W₃ * 2 ^ (2 * P.ceil_t_pow) * (P.ceil_t_pow + 1) ≤ P.v := by
  have := h.sc.w₃
  exact le_of_log_le_log ((h.power_sum_product_bound.W₃.up.mul (.two_pow_le_T _)).mul (h.power_sum_product_bound.ceil_t_pow.up.add .one_2)) h.power_sum_product_bound.v.lo (by eval_at_s_eq_eval_at_t_plus_offset h)
theorem pow_exp_T_half_plus_2_plus_kt_times_T_pow_C3_le_v : 2 ^ (P.T / 2 + 2 * P.ceil_t_pow + P.kt) * P.T ^ pair_four_eq_neg.C₃ ≤ P.v := by
  have := h.sc.residue_subfield
  have := h.sc.kt
  exact le_of_log_le_log ((le_pow_two.two_pow_le_T _).mul ((h.triple_T_in.Le_antitone (by omega)).pow _)) h.power_sum_product_bound.v.lo (by eval_at_s_eq_eval_at_t_plus_offset h)
theorem C3_times_v0_le_v : pair_four_eq_neg.C₃ * P.v₀ ≤ P.v := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem z_sq_times_lam_times_v_le_2_pow_T : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T := by
  macro_name h
  ad_mul_vec_mem_iff h
theorem two_le_2 : 2 ≤ P.ceil_t_pow := by eval_at_s_eq_eval_at_t_plus_offset h

end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.Choice
