import Proofs.diophantine_approx_consequence
import Proofs.witt_vector_map_commute
import Proofs.companion_matrix_inverse
import Proofs.normalized_weight_identity
import Proofs.weight_bound_implication
import Proofs.differential_witt_shift
import Proofs.witt_vector_weight_decomposition
import Proofs.quadratic_bound_opaque
import Proofs.pow_two_growth_cond
import Proofs.primitive_recursive_bound
import Proofs.flat_composition_lift
import Proofs.witt_vector_polynomial_bounds
import Proofs.weighted_degree_support_4

namespace bounded_height_framework.height_bound_framework.witt_approximation_core

theorem diophantine_approximation_existence_witt_approximation_core (m N : ℕ) (hN : 2 * m + 3 ≤ N) : homogeneous_factor_existence_property m N ((N + 1) ^ (4 * m + 2)) := by
  have le : weighted_degree_support.bound_r_m_N 2 m N ≤ (N + 1) ^ (4 * m + 2) :=
    calc _ ≤ (N + 1) * (N + 1) * (N + 1) ^ (2 * m) * (N + 1) ^ (2 * m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
            ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))
      _ = _ := by ring
  intro p _ hp K _ _ Q γ h₀ h₁ h₂
  obtain ⟨h, δ, a, b, c, e⟩ := weighted_degree_support.elim p K 2 m N Q γ (by omega) (le.trans_lt hp) h₀ h₁ h₂
  exact ⟨h, δ, a, b, c.trans le, e⟩

theorem computable_approximation_triple (q : ℕ) : uniform_existence_property q (shifted_composite_expr q) (half_power_of_two q) (bound_l q) :=
  diophantine_approximation_consequence (implied_property_from_hypotheses (from_hF witt_vector_map_commutes_corollary) normalized_weight_identity_result) (opaque_composition_statement differential_shifts_witt_index_alias weighted_homogeneous_component_preservation_holds)
    (fun q l => bounded_height_framework.E.witt_approximation_core.polynomial_function_family.sum_bound_implies_matrix_bound_witt_vector_polynomial_bounds_3 2 q _ _ l
      (bounded_height_framework.E.witt_approximation_core.polynomial_function_family.exponential_bound_expression 2 (q + 1) (offset_q_plus_four q) (linear_expr_3q_plus_16 q) (holds_witt_approximation_core_3 q).1 (holds_witt_approximation_core_3 q).2 l))
    diophantine_approximation_existence_witt_approximation_core q

theorem computable_first_function (q : ℕ) : Computable (half_power_of_two q) := (holds_witt_approximation_core_2 q).1

theorem computable_second_function (q : ℕ) : Computable (bound_l q) := (holds_witt_approximation_core_2 q).2

theorem computability_at_three :
    Computable (half_power_of_two 3) ∧ Computable (bound_l 3) ∧ uniform_existence_property 3 (shifted_composite_expr 3) (half_power_of_two 3) (bound_l 3) :=
  ⟨computable_first_function 3, computable_second_function 3, computable_approximation_triple 3⟩

end bounded_height_framework.height_bound_framework.witt_approximation_core
