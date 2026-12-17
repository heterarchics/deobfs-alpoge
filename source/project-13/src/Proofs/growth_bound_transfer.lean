import Proofs.growth_bound_existence
import Proofs.inequality_chain_bound
import Proofs.sieve_inequality_chain
import Proofs.energy_zeta_bound
import Proofs.sieve_zeta_multiplicative
import Proofs.polynomial_inequality_chain
import Proofs.sieve_separation_bound
import Proofs.prime_interval_power_bound

noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space E E.diophantine_sieve_construction E.main_result_estimates

theorem growth_bound_instance {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((threshold_max_approximation_framework 2000 n : ℝ) + 1) ^ 3 ≤ t)
    (left_kernel_of_one_minus_eps : t ^ (exponent_bound_formula_main_result_estimates n * 530) ≤ J)
    (nonvanishing_log_representation : Real.log J ≤ t) : growth_param_conditions n (exponent_bound_formula_main_result_estimates n) (exponent_bound_formula_main_result_estimates n * 530) 2000 J t := by
  have m0 : (0 : ℝ) ≤ threshold_max_approximation_framework 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ threshold_max_approximation_framework 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have double_poly_map : 2000 ≤ threshold_max_approximation_framework 2000 n := le_max_right _ _
  have box_set : (threshold_max_approximation_framework 2000 n : ℝ) + 1 ≤ ((threshold_max_approximation_framework 2000 n : ℝ) + 1) ^ 3 :=
      le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((threshold_max_approximation_framework 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have power_2 : ∀ k ≤ exponent_bound_formula_main_result_estimates n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans left_kernel_of_one_minus_eps
  have transpose_J_fromRows_identity : t ≤ J := by simpa using power_2 1 (by unfold exponent_bound_formula_main_result_estimates; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2
      (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (exponent_bound_formula_main_result_estimates n * 530) ≤ J := left_kernel_of_one_minus_eps
  have partition_data : ((exponent_bound_formula_main_result_estimates n * 530 : ℕ) : ℝ) ≤ t :=
    calc ((exponent_bound_formula_main_result_estimates n * 530 : ℕ) : ℝ) ≤ (exponent_bound_formula_main_result_estimates n * 530 : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (exponent_bound_formula_main_result_estimates n * 530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := nonvanishing_log_representation
  exact ⟨nonvanishing_log_representation, by linarith, by unfold exponent_bound_formula_main_result_estimates; omega, ⟨partition_data, by linarith, by nlinarith⟩, hC,
    power_2 _ (by unfold exponent_bound_formula_main_result_estimates; omega)⟩

theorem log_J_le_t_from_growth {n K : ℕ} {J t : ℝ} (hn : 0 < n)
    (hT : 10 ^ 6 * ((threshold_max_approximation_framework 2000 n : ℝ) + 1) ^ 3 ≤ t) (left_kernel_of_one_minus_eps : t ^ K ≤ J)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have m0 : (0 : ℝ) ≤ threshold_max_approximation_framework 2000 n := Nat.cast_nonneg _
  have box_set : (1 : ℝ) ≤ ((threshold_max_approximation_framework 2000 n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t1 : (1 : ℝ) ≤ t := by linarith
  have relative_measure_of_cell_submodule : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans left_kernel_of_one_minus_eps)
  have power_2 : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have sq : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

theorem implication_to_main_goal_holds : approximation_implies_combinatorial_existence_power_of_two_bounds_2 := by
  intro hL A d hc n J t 𝔖 hn hT left_kernel_of_one_minus_eps not_indep_x h𝔖 card
  have hB := growth_bound_instance hT left_kernel_of_one_minus_eps (log_J_le_t_from_growth hn hT left_kernel_of_one_minus_eps not_indep_x)
  have t_ge_twenty : (20 : ℝ) ≤ t := by linarith [hB.t_lower_bound.2.1, Nat.cast_nonneg (α := ℝ) n]
  have power_2 : ∀ k ≤ exponent_bound_formula_main_result_estimates n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans left_kernel_of_one_minus_eps
  have lifts := hL d hc n J t hn hT hB.t_pow_c_le_j not_indep_x
  have small : 3 * diophantine_sieve_construction.inv_sq t < 1 - 1 / 2 := by
    have : diophantine_sieve_construction.inv_sq t ≤ (20 : ℝ)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) t_ge_twenty) 2
    linarith
  obtain ⟨ζ, ζ', good_set_exists, coproduct_filter_object⟩ := main_existence_with_approximation_diophantine_sieve_construction (θ := 1 / 2) le_rfl (by norm_num)
      (by linarith [hB.b_lower_bound])
    (by linarith) small (power_2 _ (by unfold exponent_bound_formula_main_result_estimates; omega)) (by linarith [hB.U36_one_plus_U_bound]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := diophantine_sieve_construction.sieve_data_bundle.witt_vector_main_conditional_chain_instance
      (bounded_height_framework.E.sieve_data_bundle.approximation_transfer_3.prime_approx_conditional_power_inequality_approximation bounded_height_framework.E.sieve_data_bundle.approximation_transfer_3.power_inequality_for_large_J)
    (diophantine_sieve_construction.sieve_data_bundle.is_sieve_inequality_chain_bounds diophantine_sieve_construction.sieve_data_bundle.approximation_existence_property_sieve_inequality_chain_bounds)
        (diophantine_sieve_construction.sieve_data_bundle.hypothesis_implies_zeta_bound_result bounded_height_framework.E.sieve_data_bundle.main_result_31)
    diophantine_sieve_construction.sieve_data_bundle.zeta_multiplicative_and_continuity_property_sieve_inequality_chain_bounds diophantine_sieve_construction.sieve_data_bundle.eta_inequality_chain_bound.inequality_chain_bound_holds
    ⟨exponent_bound_formula_main_result_estimates n, exponent_bound_formula_main_result_estimates n * 530, 2000, J, t, hc, hB, ζ, ζ', good_set_exists, coproduct_filter_object⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end bounded_height_framework.power_of_two_bounds_2

end

namespace bounded_height_framework.power_of_two_bounds_2
open E main_result_estimates

theorem power_bound_inequality_natural {n : ℕ} (hn : 0 < n) : exponent_bound_formula_main_result_estimates n * 530 ≤ 2 ^ 21 * n := by
  unfold exponent_bound_formula_main_result_estimates threshold_max_approximation_framework
  omega

theorem intermediate_value_property_holds : intermediate_value_property := by
  intro n Q J hn hQ left_kernel_of_one_minus_eps
  have h_val_equiv := power_bound_inequality_natural hn
  have hK0 : 0 < exponent_bound_formula_main_result_estimates n * 530 := by unfold exponent_bound_formula_main_result_estimates; omega
  generalize exponent_bound_formula_main_result_estimates n * 530 = K at left_kernel_of_one_minus_eps h_val_equiv hK0 ⊢
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast hK0
  have k_le_bound : (K : ℝ) ≤ 2 ^ 21 * n := by exact_mod_cast h_val_equiv
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have three : Real.exp (100 * n ^ 2) ≤ 3 ^ (100 * n ^ 2) := by
    have e : Real.exp (100 * n ^ 2) = Real.exp 1 ^ (100 * n ^ 2) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have p1 : (1 : ℝ) ≤ 3 ^ (100 * n ^ 2) := one_le_pow₀ (by norm_num)
  have valuation_maximal_ideal_adjoin : 0 < Q * 3 ^ (100 * n ^ 2) := by positivity
  have eisenstein_lambert_series : 0 < J := (pow_pos valuation_maximal_ideal_adjoin _).trans_le left_kernel_of_one_minus_eps
  obtain ⟨y, hy⟩ : ∃ y, Real.log J = K * y := ⟨Real.log J / K, by field_simp⟩
  have hB : Q * 3 ^ (100 * n ^ 2) ≤ Real.exp y := by
    rw [← Real.exp_log valuation_maximal_ideal_adjoin, Real.exp_le_exp]
    have := Real.log_le_log (pow_pos valuation_maximal_ideal_adjoin _) left_kernel_of_one_minus_eps
    rw [Real.log_pow, hy] at this
    exact le_of_mul_le_mul_left this (by linarith)
  have h_lower_bound_7 : 100 * (n : ℝ) ^ 2 ≤ y := Real.exp_le_exp.1 (three.trans (le_trans (by nlinarith) hB))
  refine ⟨Real.exp y, le_trans (by nlinarith)
      hB, by rw [← Real.exp_nat_mul, ← hy, Real.exp_log eisenstein_lambert_series], ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, y = 4 * n * x := ⟨y / (4 * n), by field_simp⟩
  have h_x_lower_bound : 25 * (n : ℝ) ≤ x := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 4 * (n : ℝ) by linarith)
    nlinarith
  have x0 : 25 ≤ x := by linarith
  have taylor : x ^ 12 / (12 : ℕ).factorial ≤ Real.exp x :=
      Real.pow_div_factorial_le_exp x (by linarith) 12
  have fact : ((12 : ℕ).factorial : ℝ) = 479001600 := by norm_num [Nat.factorial]
  have nine : (25 : ℝ) ^ 9 ≤ x ^ 9 := pow_le_pow_left₀ (by norm_num) x0 9
  have box_set : 625 * ((n : ℝ) * n * x) ≤ x ^ 3 := by
    have : 25 * (n : ℝ) * (25 * n) ≤ x * x := mul_le_mul h_x_lower_bound h_x_lower_bound (by linarith) (by linarith)
    nlinarith
  have nn : 25 ≤ (n : ℝ) * n * x := by nlinarith
  have small : 7000 * x ^ 3 ≤ Real.exp x := by
    refine le_trans ?_ taylor
    rw [fact, le_div_iff₀ (by norm_num), show x ^ 12 = x ^ 9 * x ^ 3 by ring]
    have : 0 ≤ x ^ 3 := by positivity
    nlinarith
  have step_inductive_advance : 5 ≤ Real.exp (x / 2) := le_trans (by linarith) (Real.add_one_le_exp _)
  have base : 2 * Real.log J + 4 ≤ Real.exp (x / 2) * Real.exp x := by
    have h₁ : (K : ℝ) * y ≤ 2 ^ 21 * n * (4 * n * x) := by
      rw [hx]; exact mul_le_mul_of_nonneg_right k_le_bound (by positivity)
    have h₂ : 5 * Real.exp x ≤ Real.exp (x / 2) * Real.exp x :=
        mul_le_mul_of_nonneg_right step_inductive_advance (Real.exp_pos _).le
    rw [hy]
    nlinarith
  have relative_measure_of_cell_submodule : 0 ≤ 2 * Real.log J + 4 := by
    have : 0 ≤ (K : ℝ) * y := by rw [hx]; positivity
    rw [hy]; linarith
  have root : √(Real.exp y) = Real.exp (n * (x / 2)) * (Real.exp (x / 2) * Real.exp x) ^ n := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_half, hx]
    congr 1
    ring
  rw [root]
  refine mul_le_mul (step_inductive_advance.trans (Real.exp_le_exp.2 (by nlinarith))) (pow_le_pow_left₀ relative_measure_of_cell_submodule base n)
      (pow_nonneg relative_measure_of_cell_submodule n)
    (Real.exp_pos _).le

theorem polynomial_power_of_two_bound (j : ℕ) : j ^ 2 * (j + 300) ≤ 2 ^ (15 + 3 * (j / 11)) := by
  have key : ∀ q : ℕ, (11 * q + 10) ^ 2 * (11 * q + 310) ≤ 2 ^ (15 + 3 * q) := by
    intro q
    induction q with
    | zero => norm_num
    | succ q ih =>
      rw [show 15 + 3 * (q + 1) = 15 + 3 * q + 3 by ring, pow_add]
      refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
      nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]
  exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)) (key (j / 11))

theorem triple_implication_to_bound_instance : size_depth_complexity_upper_bounds := by
  intro size height j hj
  have reduction_coordinate_height_dichotomy : 6 ≤ adelic_transcendence_setup.linear_index j := by unfold adelic_transcendence_setup.linear_index; omega
  have h_depth_bound : 64 ≤ adelic_transcendence_setup.depth j := (Nat.pow_le_pow_right (by norm_num) reduction_coordinate_height_dichotomy : 2 ^ 6 ≤
      2 ^ adelic_transcendence_setup.linear_index j)
  have box_set : (adelic_transcendence_setup.depth j + 1) ^ 3 ≤ 2 * 2 ^ (3 * adelic_transcendence_setup.linear_index j) := by
    rw [mul_comm 3, pow_mul]
    change _ ≤ 2 * adelic_transcendence_setup.depth j ^ 3
    generalize adelic_transcendence_setup.depth j = D at h_depth_bound
    nlinarith [Nat.mul_le_mul_right (D * D) h_depth_bound, Nat.mul_le_mul_right D h_depth_bound]
  have H := height size growth_bound_natural_number_function (2 ^ 26 * (adelic_transcendence_setup.depth j + 1)) j hj (by omega) fun m hm => by
    generalize adelic_transcendence_setup.depth j = D at h_depth_bound hm
    have sq : 1400 ≤ (D + 1) ^ 2 := by nlinarith
    have h₁ : 100 ^ 200 ≤ m :=
      calc 100 ^ 200 ≤ (2 ^ 7) ^ 200 := Nat.pow_le_pow_left (by norm_num) 200
        _ = 2 ^ (7 * 200) := (pow_mul _ _ _).symm
        _ ≤ m := (Nat.pow_le_pow_right (by norm_num) sq).trans hm
    have h₂ : 3 ^ (100 * (D + 1) ^ 2) ≤ m ^ 200 :=
      calc 3 ^ (100 * (D + 1) ^ 2) ≤ (2 ^ 2) ^ (100 * (D + 1) ^ 2) :=
            Nat.pow_le_pow_left (by norm_num) _
        _ = (2 ^ (D + 1) ^ 2) ^ 200 := by
          rw [← pow_mul, ← pow_mul, show 2 * (100 * (D + 1) ^ 2) = (D + 1) ^ 2 * 200 by ring]
        _ ≤ m ^ 200 := Nat.pow_le_pow_left hm 200
    have h₃ : (100 * m ^ 3) ^ 200 * 3 ^ (100 * (D + 1) ^ 2) ≤ m ^ 801 := by
      rw [mul_pow, ← pow_mul, show 801 = 1 + 3 * 200 + 200 from rfl, pow_add, pow_add, pow_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h₁) h₂
    have m1 : 0 < m := lt_of_lt_of_le (by positivity) hm
    refine (Nat.pow_le_pow_left h₃ _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right m1 ?_
    unfold exponent_bound_formula_main_result_estimates threshold_max_approximation_framework
    omega
  refine H.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  calc 2 ^ 28 * j ^ 2 * (j + 300) * (adelic_transcendence_setup.depth j + 1) ^ 2 * (2 ^ 26 * (adelic_transcendence_setup.depth j + 1))
      = 2 ^ 54 * (j ^ 2 * (j + 300)) * (adelic_transcendence_setup.depth j + 1) ^ 3 := by ring
    _ ≤ 2 ^ 54 * 2 ^ (15 + 3 * (j / 11)) * (2 * 2 ^ (3 * adelic_transcendence_setup.linear_index j)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (polynomial_power_of_two_bound j)) box_set
    _ = 2 ^ (54 + (15 + 3 * (j / 11)) + (1 + 3 * adelic_transcendence_setup.linear_index j)) := by
        rw [pow_add 2 (54 + _), pow_add 2 54, pow_add 2 1, pow_one]
    _ ≤ 2 ^ (12 * j + 65) := Nat.pow_le_pow_right (by norm_num) (by unfold adelic_transcendence_setup.linear_index; omega)

end bounded_height_framework.power_of_two_bounds_2
