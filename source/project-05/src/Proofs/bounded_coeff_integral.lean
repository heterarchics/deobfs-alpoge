import Proofs.integral_approximation

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms.solution_search_encoding

def bounded_coefficients_integral_bound : Prop := ∀ (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (K : intermediate_field_Q_galois_scheme_definitions) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k,
    T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encode_2 β δ) →
      ∀ x ∈ finset_with_shifted_params T e C δ b, ∃ A : proper_integral_group_obj K, cover_condition b (encode_2 β δ) A ∧
        compatibility_condition_algebraic_height_bounds_5 (x.mv_to_adjoin β) A

theorem bounded_coefficients_integral_bound_holds : bounded_coefficients_integral_bound :=
  fun _ _ _ _ _ _ _ table _ b δ₀ int => (integral_element_approximation_solution_search_encoding table δ₀ int _ b).1

end matrix_quadratic_forms.solution_search_encoding
