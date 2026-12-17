import Proofs.bounded_number_field_witness

namespace matrix_quadratic_forms_2

open Matrix

variable {g h : ℕ}

def integral_factorization_condition (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (k : ℕ) : Prop :=
  ∃ r ≤ k, ∃ (A : Fin r → Matrix (Fin h) (Fin g) ℂ) (Φ : Fin r → Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ),
    (∀ i, A i * extend_omega Ω = extend_omega W * (Φ i).map ((↑) : ℤ → ℂ)) ∧
      ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ

def computable_lattice_containment_bound : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h t : ℕ) (Λ : AddSubgroup (Fin g → ℂ))
  (W : Matrix (Fin h) (Fin h) ℂ) j, 2 * h ≤ t → is_polarizable_by Λ W → star_analytic_gauge_data (extend_omega W) j →
  bounded_integral_multiples j (-J (Fin h) ℤ) t → ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, ring_automorphism_lifting.K.symmetric_positive_definite_imaginary Ω ∧ N.det ≠ 0 ∧
    (∀ z, N *ᵥ z ∈ Λ → z ∈ lattice_from_period_matrix_abelian_variety_classification Ω) ∧ (∀ z ∈ lattice_from_period_matrix_abelian_variety_classification Ω, (H t).factorial • N *ᵥ z ∈ Λ) ∧
      integral_factorization_condition Ω W (H t).factorial

def computable_degree_bound_for_number_field : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h k n : ℕ) (L : galois_stabilizer_spec.field_structure_def) [NumberField L]
  (z : theta_data_structure g 8 L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k ≤ n → k ≠ 0 → Module.finrank ℚ L ≤ n → ring_automorphism_lifting.K.symmetric_positive_definite_imaginary W →
  bounded_height_representation_matrix_quadratic_forms n W → integral_factorization_condition z.Ω W k → bounded_height_representation_matrix_quadratic_forms (H n) z.Ω

end matrix_quadratic_forms_2
