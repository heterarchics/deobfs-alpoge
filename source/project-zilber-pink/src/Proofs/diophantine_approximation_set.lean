import Proofs.eta_inequality_chain
import Proofs.sieve_inequality_bounds_2
import Proofs.prime_sandwich_inequality
import Proofs.zeta_sieve_bounds
import Proofs.polynomial_inequality_chain
import Proofs.multilinear_energy_bound
import Proofs.prime_power_smooth_sieve

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_sieve_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

theorem diophantine_approximation_bound_diophantine_sieve_construction {M n : ℕ} {c₀ J t : ℝ} (hM : c₀ ≤ M) (hT : 10 ^ 6 * ((mem_sup_iff_sub_mul M n : ℝ) + 1) ^ 3 ≤ t)
    (hK : t ^ expanded_bound M n ≤ J) (nonvanishing_log_representation : Real.log J ≤ t) :
    growth_param_conditions n (coefficient_sum_norm M n) (composite_bound_approximation_framework M n) c₀ J t ∧ ∀ k ≤ expanded_bound M n, t ^ k ≤ J := by
  have m0 : (0 : ℝ) ≤ mem_sup_iff_sub_mul M n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ mem_sup_iff_sub_mul M n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have ad_J_is_idempotent_cubed : (M : ℝ) ≤ mem_sup_iff_sub_mul M n := Nat.cast_le.2 (le_max_right _ _)
  have uniform_ball : (mem_sup_iff_sub_mul M n : ℝ) + 1 ≤ ((mem_sup_iff_sub_mul M n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((mem_sup_iff_sub_mul M n : ℝ) + 1) ≤ t := by linarith
  have t_ge_twenty : (20 : ℝ) ≤ t := by linarith
  have nat_poly_bound_growth_bound_predicates : ∀ k ≤ expanded_bound M n, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hC : t ^ composite_bound_approximation_framework M n ≤ J := nat_poly_bound_growth_bound_predicates _ (by unfold expanded_bound; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have partition_data : (composite_bound_approximation_framework M n : ℝ) ≤ t :=
    calc (composite_bound_approximation_framework M n : ℝ) ≤ composite_bound_approximation_framework M n * Real.log t := le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ composite_bound_approximation_framework M n) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := nonvanishing_log_representation
  have pos : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨⟨nonvanishing_log_representation, t_ge_twenty.trans (by simpa using nat_poly_bound_growth_bound_predicates 1 (by unfold expanded_bound; omega)), by unfold coefficient_sum_norm; omega,
    ⟨partition_data, by linarith, by nlinarith⟩, hC, nat_poly_bound_growth_bound_predicates _ (by unfold expanded_bound; omega)⟩, nat_poly_bound_growth_bound_predicates⟩

theorem exists_chain_coefficient_vector {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {c₀ : ℝ} {M n : ℕ} {J t : ℝ} (hc : d.good_curve_structure c₀) (hM : c₀ ≤ M)
    (hT : 10 ^ 6 * ((mem_sup_iff_sub_mul M n : ℝ) + 1) ^ 3 ≤ t) (hK : t ^ expanded_bound M n ≤ J) (nonvanishing_log_representation : Real.log J ≤ t) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) (card : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3) :
    ∃ S : chain_threshold_structure d n, automorphic_data_axioms S (coefficient_sum_norm M n) J t ∧ growth_param_conditions n (coefficient_sum_norm M n) (composite_bound_approximation_framework M n) S.c₀ J t ∧ S.sizes = 𝔖 ∧ S.c₀ = c₀ := by
  obtain ⟨hB, nat_poly_bound_growth_bound_predicates⟩ := diophantine_approximation_bound_diophantine_sieve_construction hM hT hK nonvanishing_log_representation
  have m1 : n ≤ mem_sup_iff_sub_mul M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have double_poly_map : 10 ≤ mem_sup_iff_sub_mul M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have galois_division_valuation : (2 : ℝ) ≤ (mem_sup_iff_sub_mul M n : ℝ) := by exact_mod_cast (show 2 ≤ mem_sup_iff_sub_mul M n by omega)
  have transfer_integral_closure : c₀ ≤ (mem_sup_iff_sub_mul M n : ℝ) := hM.trans (Nat.cast_le.2 (le_max_right _ _))
  have t_ge_twenty : (20 : ℝ) ≤ t := by linarith [hB.t_lower_bound.2.1, Nat.cast_nonneg (α := ℝ) n]
  have lifts := bounded_height_framework.schanuel_constants_2.sieve_parametrized_bound d hc (b := coefficient_sum_norm M n) (c := W_divisibility_four n) le_rfl m1 double_poly_map galois_division_valuation transfer_integral_closure le_rfl le_rfl hT
    (nat_poly_bound_growth_bound_predicates _ (by unfold expanded_bound; omega)) nonvanishing_log_representation
  have small : 3 * inv_sq t < 1 - 1 / 2 := by
    have : inv_sq t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) t_ge_twenty) 2
    linarith
  obtain ⟨ζ, ζ', good_set_exists, coproduct_filter_object⟩ := main_existence_theorem_diophantine_sieve_construction (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.b_lower_bound])
    (by linarith) small (nat_poly_bound_growth_bound_predicates _ (by unfold expanded_bound; omega)) (by linarith [hB.U36_one_plus_U_bound]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := main_construction_data_additive_combinatorics_sieve.main_conditional_chain_holds (bounded_height_framework.E.main_construction_data_additive_combinatorics_sieve.polynomial_function_family.prime_approx_conditional_power_inequality_approximation bounded_height_framework.E.main_construction_data_additive_combinatorics_sieve.polynomial_function_family.power_inequality_prop_power_inequality_approximation)
    (main_construction_data_additive_combinatorics_sieve.ghost_component_equality main_construction_data_additive_combinatorics_sieve.approximation_existence_result) (main_construction_data_additive_combinatorics_sieve.multilinear_bound_implies_zeta_bound bounded_height_framework.E.main_construction_data_additive_combinatorics_sieve.multilinear_sum_bound_holds) main_construction_data_additive_combinatorics_sieve.zeta_multiplicative_continuity_property main_construction_data_additive_combinatorics_sieve.sum_index_type.inequality_chain_bound_smooth_number_sieve_bounds
    ⟨coefficient_sum_norm M n, composite_bound_approximation_framework M n, c₀, J, t, hc, hB, ζ, ζ', good_set_exists, coproduct_filter_object⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes, e⟩

end bounded_height_framework.E.diophantine_sieve_construction
