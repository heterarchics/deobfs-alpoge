import Proofs.computable_constraint_systems

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec NumberField IntermediateField

def cover_structure (b : ℕ) (δ : algebraic_closure_Q_galois_stabilizer_arithmetic) {K : field_structure_def} (A : proper_integral_group_object_galois_stabilizer_arithmetic K) : Prop :=
  dim A ≤ b ∧ ∀ (w : rule_entry K) (E : padic_data w), ‖E.e δ‖ = 1 → ramification_condition_ramification_uniformization A w

def computable_enumeration_property (R : (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ → List constraint_data_type) (b : ℕ) : Prop :=
  ∀ (α δ : algebraic_closure_Q_galois_stabilizer_arithmetic) [NumberField ℚ⟮α⟯], Module.finrank ℚ ℚ⟮α⟯ ≤ b → δ ∈ ℚ⟮α⟯ → δ ≠ 0 → IsIntegral ℤ δ →
    (∀ x ∈ R ((α, δ), b), ∃ A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, cover_structure b (2 * δ) A ∧ cone_lift_structure x A) ∧
      ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, cover_structure b (2 * δ) A → ∃ x ∈ R ((α, δ), b), cone_lift_structure x A

def main_conjecture : Prop := ∀ [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic], computable_add_mul_on_algebraic_closure →
  (elimination_height_bounds.height_bound_system → ∀ b, ∃ R, Computable R ∧ computable_enumeration_property R b) ∧
    (elimination_height_bounds.exists_computable_pair_relation_with_computability → ∃ R, Computable R ∧ ∀ b, computable_enumeration_property R b)

end matrix_quadratic_forms_2
