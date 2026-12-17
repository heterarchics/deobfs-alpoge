import Proofs.theta_matrix_quadratic_forms
import Proofs.galois_stabilizer_arithmetic

namespace matrix_quadratic_forms

open NumberField Height Matrix Module Real galois_stabilizer_spec

def height_bound_conjecture_matrix_quadratic_forms : Prop := ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k : ℕ, k ≠ 0 → ∃ (D : ℕ) (C : ℝ),
  ∀ (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (X : proper_integral_group_object_galois_stabilizer_arithmetic K) (S : Finset (rule_entry K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ tree_truncation_data X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ), finrank ℚ K ≤ d → dim X = g →
    (∀ w ∉ S, valuation_derivative_bound_linear_recurrence_and_polynomial_bounds X w) → schematization_data (U := U) t u → ring_automorphism_lifting.K.symmetric_positive_definite_imaginary Ω → N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : intermediate_field_Q_galois_stabilizer_arithmetic) (_ : NumberField L) (z : theta_data_structure (dim X) M L), z.Ω = Ω ∧ finrank ℚ L ≤ D ∧
      2 * (logHeight z.y / finrank ℚ L) ≤
        (g + ε) * ((∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)|) / finrank ℚ K) + C

end matrix_quadratic_forms
