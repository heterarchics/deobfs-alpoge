import Proofs.bounded_height_existence

namespace matrix_quadratic_forms

open NumberField Height Matrix Module galois_stabilizer_spec

variable {g : ℕ}

noncomputable def scaled_matrix_function (Ω : Matrix (Fin g) (Fin g) ℂ) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + (c.1 i : ℂ) / 8) ⬝ᵥ
    (Ω *ᵥ (fun i => n i + (c.1 i : ℂ) / 8) + fun i => (c.2 i : ℂ) / 4)))

def bounded_height_representation_matrix_quadratic_forms (H : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := ∃ (L : intermediate_field_Q_galois_stabilizer_arithmetic) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), scaled_matrix_function Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ H ∧ mulHeight y ≤ H

def linear_relation_condition (R : List (List ℤ)) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := ∀ c c', ∃ l ∈ R, (∃ a ∈ l, a ≠ 0) ∧
  l.foldr (fun (a : ℤ) s => a + scaled_matrix_function Ω c / scaled_matrix_function Ω c' * s) 0 = 0

def computable_height_bound_with_aux_matrices (P : ℕ → ℕ → Prop) : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ tree_truncation_data A σ),
    P (dim A) (finrank ℚ K) → finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n →
    (∀ (w : rule_entry K) (E : padic_data w), n < E.p → valuation_derivative_bound_linear_recurrence_and_polynomial_bounds A w) → schematization_data (U := U) t u →
    ∃ (Ω : Matrix (Fin (8 * dim A)) (Fin (8 * dim A)) ℂ) (N : Matrix _ (Fin (dim A)) ℂ) (Q : Matrix _ _ ℂ),
      ring_automorphism_lifting.K.symmetric_positive_definite_imaginary Ω ∧ (∀ z, u (Q *ᵥ N *ᵥ z) = u z) ∧
      (∀ m : _ ⊕ Fin (8 * dim A) → ℤ, u (Q *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ z, u z = 0 ↔ ∃ m : _ ⊕ Fin (8 * dim A) → ℤ, N *ᵥ z = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      bounded_height_representation_matrix_quadratic_forms (H n) Ω ∧ linear_relation_condition (R n) Ω

def computable_height_bound_with_nonsingular_matrix : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ tree_truncation_data A σ)
    (Ω N : Matrix (Fin (dim A)) (Fin (dim A)) ℂ), finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n →
    (∀ (w : rule_entry K) (E : padic_data w), n < E.p → valuation_derivative_bound_linear_recurrence_and_polynomial_bounds A w) → schematization_data (U := U) t u → ring_automorphism_lifting.K.symmetric_positive_definite_imaginary Ω → N.det ≠ 0 →
    (∀ z, u (N *ᵥ z) = 0 → ∃ m : _ ⊕ Fin (dim A) → ℤ, z = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim A) → ℤ, n.factorial • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    bounded_height_representation_matrix_quadratic_forms (H n) Ω ∧ linear_relation_condition (R n) Ω

def main_computability_statement : Prop :=
  (height_bound_exists_for_dim → ∀ g d, computable_height_bound_with_aux_matrices fun g' d' => g' = g ∧ d' ≤ d) ∧ (computable_height_bound_exists_matrix_quadratic_forms_3 → computable_height_bound_with_aux_matrices fun _ _ => True) ∧
    ∀ M C, computable_degree_bound_with_matrix_exists_matrix_quadratic_forms_2 → Computable M → Computable₂ C → height_bound_family M C → computable_height_bound_with_nonsingular_matrix

end matrix_quadratic_forms
