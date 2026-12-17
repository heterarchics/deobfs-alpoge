import Proofs.finset_integral_approximation
import Proofs.good_reduction_search
import Proofs.number_field_table_property

namespace matrix_quadratic_forms_2.solution_search_encoding

open galois_stabilizer_spec factorial_growth_bounds_and_computability

theorem number_field_basis_approximation {n : ℕ} {K : field_structure_def} [NumberField K] {β : Module.Basis (Fin n) ℚ K}
    {T : Fin n → Matrix (Fin n) (Fin n) ℤ} (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) {δ : Fin n → ℚ} (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (encode_2 β δ)) (E b : ℕ) :
    (∀ x ∈ finset_construction_from_params T E δ b, ∃ A : proper_integral_group_object_galois_stabilizer_arithmetic K, cover_structure b (encode_2 β δ) A ∧ cone_lift_structure (x.mv_to_adjoin β) A) ∧
      (bounded_height_number_field_conditions (b + n) (height_bound_formula_solution_search_encoding T δ b) (bounding_function_b_n_E (b + n) (height_bound_formula_solution_search_encoding T δ b) E) →
        ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic K, cover_structure b (encode_2 β δ) A → ∃ x ∈ finset_construction_from_params T E δ b, cone_lift_structure (x.mv_to_adjoin β) A) := by
  unfold finset_construction_from_params
  generalize bounding_function_b_n_E (b + n) (height_bound_formula_solution_search_encoding T δ b) E = S
  exact (main_bijection_for_solutions table δ₀ int (Nat.factorial_ne_zero _) (nine_divides_factorial _ S) (element_satisfies_property table)
    (fun p _ ι l => (padic_norm_unit_at_large_prime table δ₀ int p ι l).2) b (number_field_table_property table _)).imp
      (existence_good_reduction_element int (nine_divides_factorial _ S)) fun q bound => bounded_search_good_reduction table δ₀ int bound rfl rfl q

theorem basis_integral_element_approximation_solution_search_encoding_3 : basis_integral_element_approximation_solution_search_encoding_2 := fun e C h _ _ _ _ _ table _ b δ₀ int =>
  (number_field_basis_approximation table δ₀ int _ b).imp_right fun q => q (main_theorem_10 e C h _ _ _ le_rfl)

end matrix_quadratic_forms_2.solution_search_encoding
