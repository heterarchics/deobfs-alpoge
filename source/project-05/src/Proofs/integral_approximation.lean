import Proofs.integral_discriminant_bound_2
import Proofs.solution_encoding_transfer
import Proofs.matrix_table_height_bound
import Proofs.main_conjecture_encoding

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms.solution_search_encoding

open factorial_growth_bounds_and_computability

theorem integral_element_approximation_solution_search_encoding {n : ℕ} {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K]
    {β : Module.Basis (Fin n) ℚ K}
    {T : Fin n → Matrix (Fin n) (Fin n) ℤ} (table : ∀ i j, β i * β j = ∑ k,
      T i k j • β k) {δ : Fin n → ℚ} (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (encode_2 β δ)) (E b : ℕ) :
    (∀ x ∈ finset_construction_from_params T E δ b, ∃ A : proper_integral_group_obj K, cover_condition b (encode_2 β δ) A ∧
      compatibility_condition_algebraic_height_bounds_5 (x.mv_to_adjoin β) A) ∧
      (bounded_height_number_field_structure (b + n) (diophantine_bound T δ b) (aux_bne_expression (b + n) (diophantine_bound T δ b) E) →
        ∀ A : proper_integral_group_obj K, cover_condition b (encode_2 β δ) A → ∃ x ∈ finset_construction_from_params T E δ b,
          compatibility_condition_algebraic_height_bounds_5 (x.mv_to_adjoin β) A) := by
  unfold finset_construction_from_params
  generalize aux_bne_expression (b + n) (diophantine_bound T δ b) E = S
  exact (bidirectional_solution_characterization table δ₀ int (Nat.factorial_ne_zero _) (nine_divides_factorial _ S)
    (threshold_diophantine_galois_triviality table)
    (fun p _ ι l => (padic_norm_one_below_prime table δ₀ int p ι l).2) b (matrix_table_height_bound table _)).imp
      (existence_of_good_algebra_from_congruence int (nine_divides_factorial _ S)) fun q bound =>
        main_extraction_with_factorial_bound table δ₀ int bound rfl rfl q

theorem basis_integral_element_approximation_solution_search_encoding_3 : main_conjecture_statement_solution_search_encoding := fun e C h _ _ _ _ _ table _ b δ₀ int =>
  (integral_element_approximation_solution_search_encoding table δ₀ int _ b).imp_right fun q => q (main_theorem_11 e C h _ _ _ le_rfl)

end matrix_quadratic_forms.solution_search_encoding
