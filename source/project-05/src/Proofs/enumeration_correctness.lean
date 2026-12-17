import Proofs.padic_embedding_uniqueness
import Proofs.empty_module_placeholder_2
import Proofs.partial_solution_search
import Proofs.height_bound_encoding

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms.solution_search_encoding

open Finset factorial_growth_bounds_and_computability

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def enumeration_correctness_property : Prop :=
  ∀ e C, elimination_height_bounds.growth_valuation_discriminant_bounds e C → ∀ (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k,
    T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encode_2 β δ) →
      (∀ x ∈ candidate_finset_from_functions T δ e C b, ∃ A : proper_integral_group_obj K, cover_condition b (encode_2 β δ) A ∧
        compatibility_condition_algebraic_height_bounds_5 (x.mv_to_adjoin β) A) ∧
        (∀ A : proper_integral_group_obj K, cover_condition b (encode_2 β δ) A → ∃ x ∈ candidate_finset_from_functions T δ e C b,
          compatibility_condition_algebraic_height_bounds_5 (x.mv_to_adjoin β) A) ∧
          ∀ x ∈ candidate_finset_from_functions T δ e C b, ∀ y ∈ candidate_finset_from_functions T δ e C b, ∀ A B : proper_integral_group_obj K,
            compatibility_condition_algebraic_height_bounds_5 (x.mv_to_adjoin β) A → compatibility_condition_algebraic_height_bounds_5 (y.mv_to_adjoin β) B → isomorphic_modules_with_compatible_map A B → x = y

end matrix_quadratic_forms.solution_search_encoding
