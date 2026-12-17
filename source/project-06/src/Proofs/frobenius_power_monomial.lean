import Proofs.witt_vector_divisibility

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski

namespace coprime_factorization_descent_weighted_homogeneous_ideal_bound

theorem monomial_divides_iff_support_le {σ K : Type} [Field K] (s : σ →₀ ℕ) (Q : MvPolynomial σ K) :
    monomial s (1 : K) ∣ Q ↔ ∀ a ∈ Q.support, s ≤ a := by
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton (f := fun s => monomial s (1 : K)),
    mem_ideal_span_monomial_image_iff_dvd]
  refine forall₂_congr fun a ha => ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, monomial_dvd_monomial, one_dvd, and_true]
  exact or_iff_right (mem_support_iff.1 ha)

def lift_to_extended (r m : ℕ) (y : move_type r) : tree_node_tree_pullback_submodule (ring_dim r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem eq_X_pow_variable_to_witt_power_monomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : move_type r) :
    variable_to_witt p K r m y = X (lift_to_extended r m y) ^ p ^ m := by
  simp only [variable_to_witt, map_stab, aeval_X, teichm_ller_lift, WittVector.coeff_mk, lift_to_extended, ring_dim, Nat.add_sub_cancel,
    Nat.succ_pos, ↓reduceDIte]

end coprime_factorization_descent_weighted_homogeneous_ideal_bound

open coprime_factorization_descent_weighted_homogeneous_ideal_bound in
theorem coprime_factorization_descent_holds : coprime_factorization_descent_weighted_homogeneous_ideal_bound := by
  intro p _ K _ r m n y N Q hy hQ
  have boolean_component_weight : Function.Injective fun j => lift_to_extended r m (y j) := fun i j h =>
    hy (congrArg (fun v : tree_node_tree_pullback_submodule (ring_dim r m) => v.1.1) h)
  have house_pow_le_pow_house : ∀ j, variable_to_witt p K r m (y j) ^ N j = monomial (Finsupp.single (lift_to_extended r m (y j)) (p ^ m * N j)) 1 := by
    intro j
    rw [eq_X_pow_variable_to_witt_power_monomial, ← pow_mul, X_pow_eq_monomial]
  have H_product_rule : (∏ j, variable_to_witt p K r m (y j) ^ N j) =
      monomial (∑ j, Finsupp.single (lift_to_extended r m (y j)) (p ^ m * N j)) 1 := by
    simp only [house_pow_le_pow_house, monomial_sum_one]
  rw [← dvd_iff_exists_eq_mul_right, H_product_rule, monomial_divides_iff_support_le]
  intro a ha u
  rw [Finsupp.finsetSum_apply]
  by_cases hu : ∃ j, lift_to_extended r m (y j) = u
  · obtain ⟨j, rfl⟩ := hu
    rw [Finset.sum_eq_single j (fun i _ hij => Finsupp.single_eq_of_ne (fun h => hij (boolean_component_weight h.symm)))
      (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
    have hj := hQ j
    rw [← dvd_iff_exists_eq_mul_right, house_pow_le_pow_house, monomial_divides_iff_support_le] at hj
    simpa using hj a ha (lift_to_extended r m (y j))
  · simp only [not_exists] at hu
    rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (hu i))]
    exact Nat.zero_le _

end bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.polynomial_data_structure
