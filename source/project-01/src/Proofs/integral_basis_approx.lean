import Proofs.number_field_basis_approx

namespace matrix_quadratic_forms_2.solution_search_encoding

open galois_stabilizer_spec

def integral_basis_approximation_property : Prop := ∀ (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (K : field_structure_def) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encode_2 β δ) →
      ∀ x ∈ finset_with_shifted_params T e C δ b, ∃ A : proper_integral_group_object_galois_stabilizer_arithmetic K, cover_structure b (encode_2 β δ) A ∧ cone_lift_structure (x.mv_to_adjoin β) A

theorem integral_basis_approximation_holds : integral_basis_approximation_property := fun _ _ _ _ _ _ _ table _ b δ₀ int => (number_field_basis_approximation table δ₀ int _ b).1

end matrix_quadratic_forms_2.solution_search_encoding
