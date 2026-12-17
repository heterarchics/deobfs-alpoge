module
public import Proofs.witt_weighted_homogeneous_ideal

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

namespace variable_lift_power_monomial

abbrev lift_to_positive_degree (r m : ℕ) (y : move_type r) : tree_node_tree_pullback_submodule (ring_dim r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem eq_X_pow_variable_to_witt_power_monomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : move_type r) :
    variable_to_witt p K r m y = X (lift_to_positive_degree r m y) ^ p ^ m := by
  simp [variable_to_witt, map_stab, teichm_ller_lift, ring_dim, lift_to_positive_degree]

theorem power_as_monomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : move_type r) (N : ℕ) :
    variable_to_witt p K r m y ^ N = monomial (Finsupp.single (lift_to_positive_degree r m y) (p ^ m * N)) 1 := by
  rw [eq_X_pow_variable_to_witt_power_monomial, ← pow_mul, X_pow_eq_monomial]

theorem single_eq_N_mul_omega (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : move_type r) (N : ℕ) (ω : move_type r → ℝ) :
    dual_vector_sum_formula p ω (Finsupp.single (lift_to_positive_degree r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [dual_vector_sum_formula, Finsupp.weight_single, nsmul_eq_mul]
  simp only [monomial_weight, ring_dim]
  push_cast
  field_simp
  ring

end variable_lift_power_monomial

open variable_lift_power_monomial in
theorem valuation_divisibility_descent_holds : variable_lift_power_monomial := by
  intro p _ K _ r m y N Q R ω γ hQ hmem
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (lift_to_positive_degree r m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, power_as_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have total_coeff_degree : dual_vector_sum_formula p ω (Finsupp.single (lift_to_positive_degree r m y) (p ^ m * N) + a) ≤ γ := hmem (Finset.mem_coe.mpr hs)
  rw [weighted_sum_additive_in_finsupp, single_eq_N_mul_omega] at total_coeff_degree
  show dual_vector_sum_formula p ω a ≤ γ - N * ω y
  linarith

end bounded_height_framework.height_bound_framework.polynomial_data_structure
