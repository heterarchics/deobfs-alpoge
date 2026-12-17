import Proofs.iterated_height_bound_2
import Proofs.iterated_sequence_property
import Proofs.computable_partial_sum
import Proofs.bounded_irreducible_polynomials
import Proofs.ackermann_iterated_bound

namespace bounded_height_framework.recursive_bound_theorems.ramsey_tower_bound

open bounded_height_framework.V.algebraic_independence_bounding

def tower_bound_function_ramsey_tower_bound (g d : ℕ) : ℕ := iterated_99_composition^[15] (iterated_99_composition^[8] (tower_bound_function_algebraic_independence_bounding E.e_base_sequence combined_degree_bound_bounded_height_framework)) (g + d)

theorem tower_bound_satisfies_property_ramsey_tower_bound {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    bounded_height_framework.linear_recurrence_and_polynomial_bounds.bounded_relation_property_linear_recurrence_and_polynomial_bounds g d (tower_bound_function_ramsey_tower_bound g d : ℕ) :=
  bounded_height_framework.linear_recurrence_and_polynomial_bounds.iterated_sequence_property_linear_recurrence_and_polynomial_bounds bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding.eight_iterate_satisfies_growth_function_property.growth_property_implies hg d

theorem tower_bound_computable : Computable₂ tower_bound_function_ramsey_tower_bound :=
  (bounded_height_framework.linear_recurrence_and_polynomial_bounds.computable_k_iterate (bounded_height_framework.linear_recurrence_and_polynomial_bounds.computable_k_iterate bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding.tower_bound_function_computable 8) 15).comp
    Primrec.nat_add.to_comp

theorem exists_computable_ramsey_bound :
    ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ g d, 2 ≤ g → bounded_height_framework.linear_recurrence_and_polynomial_bounds.bounded_relation_property_linear_recurrence_and_polynomial_bounds g d (A g d) :=
  ⟨tower_bound_function_ramsey_tower_bound, tower_bound_computable, fun _ d hg => tower_bound_satisfies_property_ramsey_tower_bound hg d⟩

theorem ramsey_main_result : bounded_height_framework.linear_recurrence_and_polynomial_bounds.bounded_irreducible_polynomials_exist :=
  bounded_height_framework.linear_recurrence_and_polynomial_bounds.bounded_irreducible_polynomials_from_height_bound bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding.main_height_bound_result

theorem ackermann_bound_satisfies_property {g : ℕ} (hg : 2 ≤ g) (d : ℕ) : bounded_height_framework.linear_recurrence_and_polynomial_bounds.bounded_relation_property_linear_recurrence_and_polynomial_bounds g d (ack 28 (g + d + 5) : ℕ) := by
  intro F _ _ hd K L _ _ _ _ _ _ _ _ hp hf hgen S hS
  obtain ⟨z, G, h₁, h₂, h₃, h₄, h₅⟩ := tower_bound_satisfies_property_ramsey_tower_bound hg d F hd K L hp hf hgen S hS
  refine ⟨z, G, h₁, h₂, h₃, h₄, h₅.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding.iterated_ackermann_bound_ball_containment_transcendence (g + d))) ?_)⟩
  have h₆ : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  exact add_nonneg (add_nonneg zero_le_one (div_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _))) (Real.log_nonneg h₆)

end bounded_height_framework.recursive_bound_theorems.ramsey_tower_bound
