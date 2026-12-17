import Proofs.computable_constraint_systems
import Proofs.siegel_lattice_existence
import Proofs.computable_covering_pair

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec NumberField IntermediateField Finset

def auxiliary_bound_function_matrix_quadratic_forms (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  let D := discriminant_bound_number_field.power_tower_base (bounding_function_n b + ∑ g ∈ range (32 * b + 1), M g)
  D + ∑ g ∈ range (32 * b + 1), (M g ^ g * M g ^ g * (M g ^ g * M g ^ g) + ∑ d ∈ range (D + 1), C g d)

def composed_bound_function_matrix_quadratic_forms (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  auxiliary_bound_function_matrix_quadratic_forms (scaled_enumeration_function e) fun g => composite_bound_matrix_quadratic_forms e C g (scaled_enumeration_function e g)

def computable_solution_existence : Prop := ∀ [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic], computable_add_mul_on_algebraic_closure →
  ∃ R : (ℕ × ℕ) × algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ → List constraint_data_type, Computable R ∧ ∀ (b E : ℕ) (α : algebraic_closure_Q_galois_stabilizer_arithmetic) (n : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ n →
    (∀ x ∈ R ((b, E), α, n), ∃ A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, bounded_rank_property b n A ∧ cone_lift_structure x A) ∧
      ∀ e C, elimination_height_bounds.determinant_height_bound_statement e C → composed_bound_function_matrix_quadratic_forms e C b ≤ E → Module.finrank ℚ ℚ⟮α⟯ ≤ min b n →
        (discr ℚ⟮α⟯).natAbs ≤ n → ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, bounded_rank_property b n A → ∃ x ∈ R ((b, E), α, n), cone_lift_structure x A

end matrix_quadratic_forms_2
