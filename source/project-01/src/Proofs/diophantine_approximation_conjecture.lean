import Proofs.diophantine_quadratic_forms
import Proofs.galois_stabilizer_arithmetic

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K galois_stabilizer_spec AlgebraicGeometry Matrix Height Module

def ample_line_bundle {K : field_structure_def} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} (P : valuation_ring_structure A (RingHom.id K)) : Prop :=
  ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j : ℕ, ⊤ ≤ (j • P).additive_spec_hom_left_component ⁻¹ᵁ O

def diophantine_approximation_property_matrix_quadratic_forms (g N d c : ℕ) : Prop := ∀ (K : field_structure_def) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K) (σ : K →+* ℂ) (U : _)
  (t : Fin g → _) (u : _ →+ valuation_ring_structure A σ) (Ω T : Matrix (Fin g) (Fin g) ℂ) (P : valuation_ring_structure A (RingHom.id K)) (a : V (Fin g)),
  finrank ℚ K ≤ d → dim A = g → schematization_data (U := U) t u → symmetric_positive_definite_imaginary Ω → T.det ≠ 0 →
  (∀ v, u (T *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin g → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
  u (T *ᵥ affine_transform Ω a) = valuation_ring_structure.map A σ σ.comp_id P → ample_line_bundle P →
  ∃ (L : field_structure_def) (_ : NumberField L) (o : diophantine_approximation_data_matrix_quadratic_forms g N L), finrank ℚ L ≤ c ∧ o.Ω = Ω ∧ o.a = N • a ∧
    (∃ η, o.subquadratic_height_growth η) ∧ ∀ η, o.subquadratic_height_growth η → 1 + logHeight (o.y 0) ≤ c * η

def main_conjecture_matrix_quadratic_forms : Prop := elimination_height_bounds.pls_height_bound_system →
  ∀ g N d : ℕ, g ≠ 0 → 2 * def_factorial_power_bound g ≤ N → 8 ∣ N → ∃ c, diophantine_approximation_property_matrix_quadratic_forms g N d c

end matrix_quadratic_forms_2
