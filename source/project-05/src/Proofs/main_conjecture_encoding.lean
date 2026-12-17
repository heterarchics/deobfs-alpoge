import Proofs.padic_embedding_uniqueness
import Proofs.empty_module_placeholder_2
import Proofs.partial_solution_search

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms.solution_search_encoding

open factorial_growth_bounds_and_computability

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def main_conjecture_statement_solution_search_encoding : Prop :=
  ∀ e C, elimination_height_bounds.growth_valuation_discriminant_bounds e C → ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k,
    T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encode_2 β δ) →
      (∀ x ∈ finset_with_shifted_params T e C δ b, ∃ A : proper_integral_group_obj K, cover_condition b (encode_2 β δ) A ∧
        compatibility_condition_algebraic_height_bounds_5 (x.mv_to_adjoin β) A) ∧
        ∀ A : proper_integral_group_obj K, cover_condition b (encode_2 β δ) A → ∃ x ∈ finset_with_shifted_params T e C δ b,
          compatibility_condition_algebraic_height_bounds_5 (x.mv_to_adjoin β) A

end matrix_quadratic_forms.solution_search_encoding
