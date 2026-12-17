import Proofs.diophantine_growth
import Proofs.sieve_inequality_implication
import Proofs.prime_count_lower_bound
import Proofs.eta_inequality_chain
import Proofs.sieve_inequality_chain
import Proofs.prime_zeta_bound
import Proofs.prime_power_sieve_bound
import Proofs.polynomial_sieve_inequality

noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space E E.diophantine_sieve_construction E.main_result_estimates

theorem main_inequality_consequence {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((multivariate_polynomial_homogeneous.threshold_M_n 2000 n : ℝ) + 1) ^ 3 ≤ t) (left_kernel_of_one_minus_eps : t ^ (exponent_bound_function_definition n * 530) ≤ J)
    (nonvanishing_log_representation : Real.log J ≤ t) : multivariate_polynomial_homogeneous.growth_conditions n (exponent_bound_function_definition n) (exponent_bound_function_definition n * 530) 2000 J t := by
  have m0 : (0 : ℝ) ≤ multivariate_polynomial_homogeneous.threshold_M_n 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ multivariate_polynomial_homogeneous.threshold_M_n 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have double_poly_map : 2000 ≤ multivariate_polynomial_homogeneous.threshold_M_n 2000 n := le_max_right _ _
  have box_set : (multivariate_polynomial_homogeneous.threshold_M_n 2000 n : ℝ) + 1 ≤ ((multivariate_polynomial_homogeneous.threshold_M_n 2000 n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((multivariate_polynomial_homogeneous.threshold_M_n 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have power_2 : ∀ k ≤ exponent_bound_function_definition n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans left_kernel_of_one_minus_eps
  have transpose_J_fromRows_identity : t ≤ J := by simpa using power_2 1 (by unfold exponent_bound_function_definition; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (exponent_bound_function_definition n * 530) ≤ J := left_kernel_of_one_minus_eps
  have partition_data : ((exponent_bound_function_definition n * 530 : ℕ) : ℝ) ≤ t :=
    calc ((exponent_bound_function_definition n * 530 : ℕ) : ℝ) ≤ (exponent_bound_function_definition n * 530 : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (exponent_bound_function_definition n * 530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := nonvanishing_log_representation
  exact ⟨nonvanishing_log_representation, by linarith, by unfold exponent_bound_function_definition; omega, ⟨partition_data, by linarith, by nlinarith⟩, hC,
    power_2 _ (by unfold exponent_bound_function_definition; omega)⟩

theorem log_J_le_t_bound_power_of_two_bounds_3 {n K : ℕ} {J t : ℝ} (hn : 0 < n) (hT : 10 ^ 6 * ((multivariate_polynomial_homogeneous.threshold_M_n 2000 n : ℝ) + 1) ^ 3 ≤ t) (left_kernel_of_one_minus_eps : t ^ K ≤ J)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have m0 : (0 : ℝ) ≤ multivariate_polynomial_homogeneous.threshold_M_n 2000 n := Nat.cast_nonneg _
  have box_set : (1 : ℝ) ≤ ((multivariate_polynomial_homogeneous.threshold_M_n 2000 n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t1 : (1 : ℝ) ≤ t := by linarith
  have relative_measure_of_cell_submodule : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans left_kernel_of_one_minus_eps)
  have power_2 : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have sq : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

theorem approximation_implies_combinatorial_existence_power_of_two_bounds_3 : approximation_implies_combinatorial_existence_power_of_two_bounds_2 := by
  intro hL A d hc n J t 𝔖 hn hT left_kernel_of_one_minus_eps not_indep_x h𝔖 card
  have hB := main_inequality_consequence hT left_kernel_of_one_minus_eps (log_J_le_t_bound_power_of_two_bounds_3 hn hT left_kernel_of_one_minus_eps not_indep_x)
  have t_ge_twenty : (20 : ℝ) ≤ t := by linarith [hB.growth_bound.2.1, Nat.cast_nonneg (α := ℝ) n]
  have power_2 : ∀ k ≤ exponent_bound_function_definition n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans left_kernel_of_one_minus_eps
  have lifts := hL d hc n J t hn hT hB.growth_bound_2 not_indep_x
  have small : 3 * diophantine_sieve_construction.inv_sq t < 1 - 1 / 2 := by
    have : diophantine_sieve_construction.inv_sq t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) t_ge_twenty) 2
    linarith
  obtain ⟨ζ, ζ', good_set_exists, coproduct_filter_object⟩ := main_existence_theorem_diophantine_sieve_construction (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.b_lower_bound])
    (by linarith) small (power_2 _ (by unfold exponent_bound_function_definition; omega)) (by linarith [hB.j_lower_bound_2]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := diophantine_sieve_construction.flat_approximation_data.alias_witt_vector_result (multivariate_polynomial_homogeneous.implies_count_bound_to_interval_multivariate_polynomial_homogeneous_3 multivariate_polynomial_homogeneous.prime_count_lower_bound_proof)
    (diophantine_sieve_construction.flat_approximation_data.hypothesis_implies_approximation_sieve_inequality_chain_bounds diophantine_sieve_construction.flat_approximation_data.opaque_theorem_1) (diophantine_sieve_construction.flat_approximation_data.alias_main_result_zeta_bound multivariate_polynomial_homogeneous.main_hypothesis_holds_multivariate_polynomial_homogeneous_2)
    diophantine_sieve_construction.flat_approximation_data.zeta_operational_properties_conclusion diophantine_sieve_construction.flat_approximation_data.eta_inequality_chain_bound.inequality_chain_bound_instance_eta_inequality_chain_bound_3
    ⟨exponent_bound_function_definition n, exponent_bound_function_definition n * 530, 2000, J, t, hc, hB, ζ, ζ', good_set_exists, coproduct_filter_object⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end bounded_height_framework.power_of_two_bounds_2
