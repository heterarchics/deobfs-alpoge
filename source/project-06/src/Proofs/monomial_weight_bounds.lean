import Proofs.weighted_submodule_membership

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework (bound_q_s_l_m global_bound_constant weight_function_diophantine_complexity_bounds)

namespace monomial_weight_bounds

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private abbrev embed_with_zero (r m : ℕ) (y : move_type r) : tree_node_tree_pullback_submodule (ring_dim r m) := ⟨(y, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem polynomial_X_pow_monomial (y : move_type r) (N : ℕ) :
    map_stab p (ring_dim r m) K (X y ^ N) = monomial (Finsupp.single (embed_with_zero r m y) (p ^ m * N)) 1 := by
  rw [map_pow, ← X_pow_eq_monomial]
  simp [map_stab, teichm_ller_lift, ring_dim, embed_with_zero, ← pow_mul]

private theorem witt_vector_single_valuation (y : move_type r) (N : ℕ) (ω : move_type r → ℝ) :
    degree_2 p ω (Finsupp.single (embed_with_zero r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [degree_2, Finsupp.weight_single, nsmul_eq_mul]
  simp only [eqn_to_divisor, ring_dim]
  push_cast
  field_simp
  ring

private theorem X_pow_in_weight_ball (y : move_type r) (N : ℕ) {ω : move_type r → ℝ} {γ : ℝ} (h : N * ω y ≤ γ) :
    map_stab p (ring_dim r m) K (X y ^ N) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K ω γ := by
  rw [polynomial_X_pow_monomial]
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), witt_vector_single_valuation]
  exact h

private theorem sum_le_bound {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    bound_q_s_l_m q s l m + κ ≤ global_bound_constant 1 q r s l m κ := by
  unfold global_bound_constant
  have h_r_le_r_pow4 : 0 < r ^ 4 := by positivity
  have hst : bound_q_s_l_m q s l m + κ ≤ bounded_height_framework.height_bound_framework.power_sum_coefficient_sequence 1 q s l m κ (1 + 1) := by
    simp only [bounded_height_framework.height_bound_framework.power_sum_coefficient_sequence, bounded_height_framework.height_bound_framework.bound_with_kappa]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hc : 0 < 100 * 1 * q * r ^ 4 := Nat.mul_pos (Nat.mul_pos (by norm_num) hq) h_r_le_r_pow4
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hc)

end monomial_weight_bounds

open monomial_weight_bounds in
theorem weight_membership_over_field_result : monomial_weight_bounds := by
  intro q s l m κ r hq hr p _ K _ δ hδ τ hτ
  have hN : bound_q_s_l_m q s l m + δ ≤ bound_q_s_l_m q s l m + κ := by omega
  have hS := sum_le_bound (s := s) (l := l) (m := m) (κ := κ) hq hr
  refine ⟨X_pow_in_weight_ball _ _ ?_, X_pow_in_weight_ball _ _ ?_⟩
  · simp only [Pi.one_apply, mul_one]
    exact_mod_cast hN.trans hS
  · have hw : τ move_type.index_zero_index_type_constructors_3 ≤ bounded_height_framework.height_bound_framework.height_bound_max_expression q r (τ ∘ sum_elim_shifted_fin_embedding r) := le_max_left _ _
    have h0 : 0 ≤ τ move_type.index_zero_index_type_constructors_3 := hτ _
    have hN' : ((bound_q_s_l_m q s l m + δ : ℕ) : ℝ) ≤ (bound_q_s_l_m q s l m : ℝ) + κ := by exact_mod_cast hN
    simp only [weight_function_diophantine_complexity_bounds, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_right hN' h0).trans (mul_le_mul_of_nonneg_left hw (by positivity))

end bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.polynomial_data_structure
