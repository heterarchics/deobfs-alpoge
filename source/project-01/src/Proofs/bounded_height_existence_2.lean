import Proofs.theta_matrix_quadratic_forms
import Proofs.galois_stabilizer_arithmetic

namespace matrix_quadratic_forms_2

open NumberField Height Matrix Module Real galois_stabilizer_spec

def bounded_height_point_existence (g M d D A : ℕ) : Prop :=
  ∀ (K : field_structure_def) [NumberField K] (X : proper_integral_group_object_galois_stabilizer_arithmetic K) (S : Finset (rule_entry K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ valuation_ring_structure X σ), finrank ℚ K ≤ d → dim X = g → (∀ w ∉ S, ramification_condition_ramification_uniformization X w) → schematization_data (U := U) t u →
    ∃ (L : field_structure_def) (_ : NumberField L) (z : theta_data_structure (8 * g) M L) (N : Matrix _ (Fin (dim X)) ℂ) (R : Matrix _ _ ℂ),
      finrank ℚ L ≤ D ∧ (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : _ ⊕ Fin (8 * g) → ℤ, u (R *ᵥ fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ v, u v = 0 ↔ ∃ m : _ ⊕ Fin (8 * g) → ℤ, N *ᵥ v = fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def log_integral_estimates : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M →
  height_bound_property_matrix_quadratic_forms_2 (8 * g) M C → (∀ n ≤ D (g + M + d), C n ≤ A) → bounded_height_point_existence g M d (D (g + M + d)) (D (g + M + d) * A)

def bounded_height_point_with_matrix (g M d k D A : ℕ) : Prop :=
  ∀ (K : field_structure_def) [NumberField K] (X : proper_integral_group_object_galois_stabilizer_arithmetic K) (S : Finset (rule_entry K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ valuation_ring_structure X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ), finrank ℚ K ≤ d → dim X = g →
    (∀ w ∉ S, ramification_condition_ramification_uniformization X w) → schematization_data (U := U) t u → ring_automorphism_lifting.K.symmetric_positive_definite_imaginary Ω → N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : field_structure_def) (_ : NumberField L) (z : theta_data_structure (dim X) M L), z.Ω = Ω ∧ finrank ℚ L ≤ D ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def computable_degree_bound_with_matrix_exists_matrix_quadratic_forms_2 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d k A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M → k ≠ 0 →
  height_bound_property_matrix_quadratic_forms_2 g M C → (∀ n ≤ D (g + M + d + k), C n ≤ A) →
    bounded_height_point_with_matrix g M d k (D (g + M + d + k)) (D (g + M + d + k) * A)

def height_bound_exists_for_dim : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∃ D A, bounded_height_point_existence g M d D A

def computable_height_bound_exists_matrix_quadratic_forms_3 : Prop := ∃ (M : ℕ → ℕ) (D : ℕ → ℕ → ℕ), Computable M ∧ Computable₂ D ∧
  ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ ∀ d, bounded_height_point_existence g (M g) d (D g d) (D g d)

end matrix_quadratic_forms_2
