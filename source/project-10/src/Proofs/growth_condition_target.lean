import Proofs.diophantine_growth_bounds
import Proofs.diophantine_approximation_set

noncomputable section
namespace bounded_height_framework.eventually_rat_approximation_pow4
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space E E.diophantine_sieve_construction E.lattice_approximation_construction

theorem growth_condition_implies_target {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((threshold_max_approximation_framework 2000 n : ℝ) + 1) ^ 3 ≤ t) (left_kernel_of_one_minus_eps : t ^ def_lattice_approximation_construction_4 n ≤ J)
    (nonvanishing_log_representation : Real.log J ≤ t) : growth_param_conditions n (def_lattice_approximation_construction_2 n) (def_lattice_approximation_construction_2 n * def_lattice_approximation_construction_3 n) 2000 J t := by
  have m0 : (0 : ℝ) ≤ threshold_max_approximation_framework 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ threshold_max_approximation_framework 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have double_poly_map : 2000 ≤ threshold_max_approximation_framework 2000 n := le_max_right _ _
  have box_set : (threshold_max_approximation_framework 2000 n : ℝ) + 1 ≤ ((threshold_max_approximation_framework 2000 n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((threshold_max_approximation_framework 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have power_2 : ∀ k ≤ def_lattice_approximation_construction_4 n, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans left_kernel_of_one_minus_eps
  have transpose_J_fromRows_identity : t ≤ J := by simpa using power_2 1 (by unfold def_lattice_approximation_construction_4; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (def_lattice_approximation_construction_2 n * def_lattice_approximation_construction_3 n) ≤ J := power_2 _ (by unfold def_lattice_approximation_construction_4; omega)
  have partition_data : ((def_lattice_approximation_construction_2 n * def_lattice_approximation_construction_3 n : ℕ) : ℝ) ≤ t :=
    calc ((def_lattice_approximation_construction_2 n * def_lattice_approximation_construction_3 n : ℕ) : ℝ) ≤ (def_lattice_approximation_construction_2 n * def_lattice_approximation_construction_3 n : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (def_lattice_approximation_construction_2 n * def_lattice_approximation_construction_3 n)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := nonvanishing_log_representation
  exact ⟨nonvanishing_log_representation, by linarith, by unfold def_lattice_approximation_construction_2; omega, ⟨partition_data, by linarith, by nlinarith⟩, hC,
    power_2 _ (by unfold def_lattice_approximation_construction_4; omega)⟩

theorem to_fin_n : graph_property_transfer_growth_bounds_diophantine := by
  intro hL A d hc n J t 𝔖 hn hT left_kernel_of_one_minus_eps nonvanishing_log_representation h𝔖 card
  have hB := growth_condition_implies_target hT left_kernel_of_one_minus_eps nonvanishing_log_representation
  have t_ge_twenty : (20 : ℝ) ≤ t := by linarith [hB.t_lower_bound.2.1, Nat.cast_nonneg (α := ℝ) n]
  have power_2 : ∀ k ≤ def_lattice_approximation_construction_4 n, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans left_kernel_of_one_minus_eps
  have lifts := hL d hc n J t hn hT hB.t_pow_c_le_j nonvanishing_log_representation
  have small : 3 * diophantine_sieve_construction.inv_sq t < 1 - 1 / 2 := by
    have : diophantine_sieve_construction.inv_sq t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) t_ge_twenty) 2
    linarith
  obtain ⟨ζ, ζ', good_set_exists, coproduct_filter_object⟩ := main_existence_theorem_diophantine_sieve_construction (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.b_lower_bound])
    (by linarith) small (power_2 _ (by unfold def_lattice_approximation_construction_4; omega)) (by linarith [hB.U36_one_plus_U_bound]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := diophantine_sieve_construction.sieve_data_bundle.main_conditional_chain_holds (bounded_height_framework.E.sieve_data_bundle.approximation_transfer_3.prime_approx_conditional_power_inequality_approximation bounded_height_framework.E.sieve_data_bundle.approximation_transfer_3.power_inequality_prop_power_inequality_approximation)
    (diophantine_sieve_construction.sieve_data_bundle.ghost_component_equality diophantine_sieve_construction.sieve_data_bundle.approximation_existence_result) (diophantine_sieve_construction.sieve_data_bundle.multilinear_bound_implies_zeta_bound bounded_height_framework.E.sieve_data_bundle.multilinear_sum_bound_holds)
    diophantine_sieve_construction.sieve_data_bundle.zeta_multiplicative_continuity_property diophantine_sieve_construction.sieve_data_bundle.eta_inequality_chain_bound.inequality_chain_bound_smooth_number_sieve_bounds
    ⟨def_lattice_approximation_construction_2 n, def_lattice_approximation_construction_2 n * def_lattice_approximation_construction_3 n, 2000, J, t, hc, hB, ζ, ζ', good_set_exists, coproduct_filter_object⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end bounded_height_framework.eventually_rat_approximation_pow4
