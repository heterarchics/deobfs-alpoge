import Proofs.power_two_bound_existence
import Proofs.diophantine_approximation_set

noncomputable section
namespace bounded_height_framework.power_of_two_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space E E.diophantine_sieve_construction E.main_result_estimates

theorem diophantine_approximation_bound_from_growth {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((mem_sup_iff_sub_mul 2000 n : ℝ) + 1) ^ 3 ≤ t) (left_kernel_of_one_minus_eps : t ^ (exponent_bound_formula_main_result_estimates n * 530) ≤ J)
    (nonvanishing_log_representation : Real.log J ≤ t) : growth_param_conditions n (exponent_bound_formula_main_result_estimates n) (exponent_bound_formula_main_result_estimates n * 530) 2000 J t := by
  have m0 : (0 : ℝ) ≤ mem_sup_iff_sub_mul 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ mem_sup_iff_sub_mul 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have double_poly_map : 2000 ≤ mem_sup_iff_sub_mul 2000 n := le_max_right _ _
  have uniform_ball : (mem_sup_iff_sub_mul 2000 n : ℝ) + 1 ≤ ((mem_sup_iff_sub_mul 2000 n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((mem_sup_iff_sub_mul 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have nat_poly_bound_growth_bound_predicates : ∀ k ≤ exponent_bound_formula_main_result_estimates n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans left_kernel_of_one_minus_eps
  have transpose_J_fromRows_identity : t ≤ J := by simpa using nat_poly_bound_growth_bound_predicates 1 (by unfold exponent_bound_formula_main_result_estimates; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (exponent_bound_formula_main_result_estimates n * 530) ≤ J := left_kernel_of_one_minus_eps
  have partition_data : ((exponent_bound_formula_main_result_estimates n * 530 : ℕ) : ℝ) ≤ t :=
    calc ((exponent_bound_formula_main_result_estimates n * 530 : ℕ) : ℝ) ≤ (exponent_bound_formula_main_result_estimates n * 530 : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (exponent_bound_formula_main_result_estimates n * 530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := nonvanishing_log_representation
  exact ⟨nonvanishing_log_representation, by linarith, by unfold exponent_bound_formula_main_result_estimates; omega, ⟨partition_data, by linarith, by nlinarith⟩, hC,
    nat_poly_bound_growth_bound_predicates _ (by unfold exponent_bound_formula_main_result_estimates; omega)⟩

theorem log_J_le_t_bound_power_of_two_bounds_2 {n K : ℕ} {J t : ℝ} (hn : 0 < n) (hT : 10 ^ 6 * ((mem_sup_iff_sub_mul 2000 n : ℝ) + 1) ^ 3 ≤ t) (left_kernel_of_one_minus_eps : t ^ K ≤ J)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have m0 : (0 : ℝ) ≤ mem_sup_iff_sub_mul 2000 n := Nat.cast_nonneg _
  have uniform_ball : (1 : ℝ) ≤ ((mem_sup_iff_sub_mul 2000 n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t1 : (1 : ℝ) ≤ t := by linarith
  have p_adic_prime_nonzero : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans left_kernel_of_one_minus_eps)
  have nat_poly_bound_growth_bound_predicates : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have sq : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

theorem main_hypothesis_implies_combinatorial_existence : approximation_implies_combinatorial_existence_power_of_two_bounds_2 := by
  intro hL A d hc n J t 𝔖 hn hT left_kernel_of_one_minus_eps not_indep_x h𝔖 card
  have hB := diophantine_approximation_bound_from_growth hT left_kernel_of_one_minus_eps (log_J_le_t_bound_power_of_two_bounds_2 hn hT left_kernel_of_one_minus_eps not_indep_x)
  have t_ge_twenty : (20 : ℝ) ≤ t := by linarith [hB.t_lower_bound.2.1, Nat.cast_nonneg (α := ℝ) n]
  have nat_poly_bound_growth_bound_predicates : ∀ k ≤ exponent_bound_formula_main_result_estimates n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans left_kernel_of_one_minus_eps
  have lifts := hL d hc n J t hn hT hB.t_pow_c_le_j not_indep_x
  have small : 3 * diophantine_sieve_construction.inv_sq t < 1 - 1 / 2 := by
    have : diophantine_sieve_construction.inv_sq t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) t_ge_twenty) 2
    linarith
  obtain ⟨ζ, ζ', good_set_exists, coproduct_filter_object⟩ := main_existence_theorem_diophantine_sieve_construction (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.b_lower_bound])
    (by linarith) small (nat_poly_bound_growth_bound_predicates _ (by unfold exponent_bound_formula_main_result_estimates; omega)) (by linarith [hB.U36_one_plus_U_bound]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve.main_conditional_chain_holds (bounded_height_framework.E.main_construction_data_additive_combinatorics_sieve.polynomial_function_family.prime_approx_conditional_power_inequality_approximation bounded_height_framework.E.main_construction_data_additive_combinatorics_sieve.polynomial_function_family.power_inequality_prop_power_inequality_approximation)
    (diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve.ghost_component_equality diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve.approximation_existence_result) (diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve.multilinear_bound_implies_zeta_bound bounded_height_framework.E.main_construction_data_additive_combinatorics_sieve.multilinear_sum_bound_holds)
    diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve.zeta_multiplicative_continuity_property diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve.sum_index_type.inequality_chain_bound_smooth_number_sieve_bounds
    ⟨exponent_bound_formula_main_result_estimates n, exponent_bound_formula_main_result_estimates n * 530, 2000, J, t, hc, hB, ζ, ζ', good_set_exists, coproduct_filter_object⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end bounded_height_framework.power_of_two_bounds
