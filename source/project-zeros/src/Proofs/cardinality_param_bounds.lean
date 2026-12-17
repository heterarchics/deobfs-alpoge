module
public import Proofs.flat_poly_choice_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.Choice
open cone_bound_implication_chain sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)

variable {k : natural_params_struct} {pair_four_eq_neg_2 : extended_params_struct} {P : large_params_struct} {g : guide_parameters} (h : Choice k pair_four_eq_neg_2 P g)
include h

theorem c0_at_least_one : 1 ≤ P.C₀ := by
  macro_name h; ad_mul_vec_mem_iff h
theorem c0_prime_bound : 32 * (pair_four_eq_neg_2.x + 1 + 1) * (P.C₀ + pair_four_eq_neg_2.β) ≤ P.C₀' := by
  macro_name h; ad_mul_vec_mem_iff h
theorem n0_times_c0_cubed_bound : pair_four_eq_neg_2.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n := by
  macro_name h; ad_mul_vec_mem_iff h
theorem delta_le_v0_times_two_pow_T : P.Δ ≤ P.v₀ * 2 ^ P.T := by
  macro_name h; ad_mul_vec_mem_iff h
theorem n_is_positive_choice_cardinality_bounds : 0 < P.n := by
  macro_name h; ad_mul_vec_mem_iff h
theorem n_le_T_choice_cardinality_bounds_3 : P.n ≤ P.T := by
  macro_name h; ad_mul_vec_mem_iff h
theorem bound_256C_h_le_C0_v0_2T : 256 * pair_four_eq_neg_2.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T := by
  macro_name h; ad_mul_vec_mem_iff h
theorem bound_512C_sq_le_C0 : 512 * pair_four_eq_neg_2.C ^ 2 ≤ P.C₀ := by
  macro_name h; ad_mul_vec_mem_iff h
theorem bound_256C_sq_x_beta_le_C0prime : 256 * pair_four_eq_neg_2.C ^ 2 * (pair_four_eq_neg_2.x + 2) * (P.C₀ + pair_four_eq_neg_2.β) ≤ P.C₀' := by
  macro_name h; ad_mul_vec_mem_iff h
theorem bound_C0_C0prime_beta_times_n_le_D : (P.C₀ + P.C₀' + pair_four_eq_neg_2.β) * P.n ≤ P.D := by
  macro_name h; ad_mul_vec_mem_iff h
theorem bound_3T_pow_C2_le_2_l1 : (P.T + P.T + P.T) ^ pair_four_eq_neg_2.C₂ ≤ 2 ^ (P.l + 1) := by
  refine integral_lub_minimal ((Choice.choice_triple_T_double_tau h).pow _) (ge_pow_two.is_pow_two_of_pow _) ?_
  have := (Choice.lin h).l; omega
theorem bound_card_terms_times_2_l1_le_v : (card P.W_x_T_l * card (P.instance_problem_instance_parameters_3 k) + (P.π + (P.quadratic_fourier_condition + (P.option_eval_logheight * 2 + P.rescale_modulus)))) * 2 ^ (P.l + 1) ≤ P.v := by
  macro_name h; ad_mul_vec_mem_iff h
theorem bound_2_3T4_C2_times_2_l1_le_v : 2 ^ (3 * P.T / 4 + pair_four_eq_neg_2.C₂) * 2 ^ (P.l + 1) ≤ P.v := by
  refine integral_lub_minimal (le_pow_two.mul (le_pow_two.is_pow_two_of_pow _) (le_pow_two.is_pow_two_of_pow _)) (Choice.power_2 h).v.lo ?_
  have := (Choice.sc h).sieve_complexity_bounds; nonneg_pairing_implies_vh h
theorem bound_C2_v0_le_v : pair_four_eq_neg_2.C₂ * P.v₀ ≤ P.v := by
  macro_name h; ad_mul_vec_mem_iff h
theorem bound_C2_v_le_2_T : pair_four_eq_neg_2.C₂ * P.v ≤ 2 ^ P.T := by
  macro_name h; ad_mul_vec_mem_iff h
theorem triple_T_pow_C2_le_sum_term : (P.T + P.T + P.T) ^ pair_four_eq_neg_2.C₂ ≤ P.sum_problem_instance_parameters k := by
  refine integral_lub_minimal ((Choice.choice_triple_T_double_tau h).pow _) Choice.choice_sum_lower_bound ?_
  have := (Choice.lin h).l; omega
theorem bound_W0_times_le_v : (P.W₀ + P.weight_bracket_coefficients) * P.sum_problem_instance_parameters k ≤ P.v := by
  macro_name h; ad_mul_vec_mem_iff h
theorem bound_2_3T4_C2_times_le_v : 2 ^ (3 * P.T / 4 + pair_four_eq_neg_2.C₂) * P.sum_problem_instance_parameters k ≤ P.v := by
  refine integral_lub_minimal (le_pow_two.mul (le_pow_two.is_pow_two_of_pow _) (Choice.choice_sum_upper_bound h)) (Choice.power_2 h).v.lo ?_
  have := (Choice.sc h).sieve_complexity_bounds; nonneg_pairing_implies_vh h
theorem ceil_t_pow_le_T : P.ceil_t_pow ≤ P.T := by
  macro_name h; ad_mul_vec_mem_iff h
theorem sq_ceil_t_pow_le_z_pow_e_prime : P.ceil_t_pow ^ 2 ≤ P.z ^ pair_four_eq_neg_2.e' := by
  exact integral_lub_minimal ((Choice.power_2 h).ceil_t_pow.up.pow 2) ((Choice.power_2 h).z.lo.pow _) (Choice.sc h).τ
theorem C3_le_z_choice_cardinality_bounds_3 : pair_four_eq_neg_2.C₃ ≤ P.z := by
  macro_name h; ad_mul_vec_mem_iff h
theorem log2T_plus2_pow_C3_le_lam_choice_cardinality_bounds_3 : (Nat.log 2 P.T + 2) ^ pair_four_eq_neg_2.C₃ ≤ P.lam := by
  exact integral_lub_minimal ((Choice.choice_log2_T_property_nu h).pow _) (Choice.power_2 h).lam.lo (Choice.sc h).ζ
theorem C3_mul_n_plus_log2T_sq_le_kt : pair_four_eq_neg_2.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt := by
  macro_name h; ad_mul_vec_mem_iff h
theorem W3_pow2w_le_v : P.W₃ * 2 ^ (2 * P.ceil_t_pow) * (P.ceil_t_pow + 1) ≤ P.v := by
  refine integral_lub_minimal (le_pow_two.mul (le_pow_two.mul (Choice.power_2 h).W₃.up (le_pow_two.is_pow_two_of_pow _)) (le_pow_two.add (Choice.power_2 h).ceil_t_pow.up le_pow_two.stab_one))
    (Choice.power_2 h).v.lo ?_
  have := (Choice.sc h).w₃; nonneg_pairing_implies_vh h
theorem pow_T_half_mul_T_powC3_le_v : 2 ^ (P.T / 2 + 2 * P.ceil_t_pow + P.kt) * P.T ^ pair_four_eq_neg_2.C₃ ≤ P.v := by
  have hτ : pair_four_eq_neg_2.C₃ * (g.τ + 16) ≤ pair_four_eq_neg_2.C₃ * (2 * g.τ) := Nat.mul_le_mul_left _ (by nonneg_pairing_implies_vh h)
  refine integral_lub_minimal (le_pow_two.mul (le_pow_two.is_pow_two_of_pow _) ((Choice.choice_T_tau_plus_16 h).pow _)) (Choice.power_2 h).v.lo ?_
  have := (Choice.sc h).sieve_complexity_bounds; have := (Choice.sc h).kt; nonneg_pairing_implies_vh h
theorem C3_mul_v0_le_v : pair_four_eq_neg_2.C₃ * P.v₀ ≤ P.v := by
  macro_name h; ad_mul_vec_mem_iff h
theorem z2_lam_v_le_2T : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T := by
  macro_name h; ad_mul_vec_mem_iff h
theorem two_le_ceil_t_pow : 2 ≤ P.ceil_t_pow := by
  macro_name h; ad_mul_vec_mem_iff h

end entropy_decomposition_determinant.circuit_complexity_encoding.Choice
