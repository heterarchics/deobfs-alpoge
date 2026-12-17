import Proofs.rational_solution_decidability
import Proofs.matrix_height_bound

namespace matrix_quadratic_forms_2.solution_search_encoding

open galois_stabilizer_spec factorial_growth_bounds_and_computability

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def finset_construction_from_params (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (solution_encoding_type n) :=
  let S := bounding_function_b_n_E (b + n) (height_bound_formula_solution_search_encoding T δ b) E
  let k := (aux_func_bS_composition (b + n) S).factorial
  let H := aux_func_bnS_expansion (b + n) (height_bound_formula_solution_search_encoding T δ b) S + 2 * scaled_tower_exponent_bound b k ^ 2
  candidate_solution_finset_solution_search_encoding_3 T δ b k H (dim_param_b_definition T H)

def finset_with_shifted_params (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (solution_encoding_type n) :=
  finset_construction_from_params T (composed_bound_function_matrix_quadratic_forms e C (b + n)) δ b

def basis_integral_element_approximation_solution_search_encoding_2 : Prop := ∀ e C, elimination_height_bounds.determinant_height_bound_statement e C → ∀ (K : field_structure_def) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encode_2 β δ) →
      (∀ x ∈ finset_with_shifted_params T e C δ b, ∃ A : proper_integral_group_object_galois_stabilizer_arithmetic K, cover_structure b (encode_2 β δ) A ∧ cone_lift_structure (x.mv_to_adjoin β) A) ∧
        ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic K, cover_structure b (encode_2 β δ) A → ∃ x ∈ finset_with_shifted_params T e C δ b, cone_lift_structure (x.mv_to_adjoin β) A

end matrix_quadratic_forms_2.solution_search_encoding
