import Proofs.computable_enumeration

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec NumberField IntermediateField

def computable_integral_element_list (R : (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ → List constraint_data_type) (b : ℕ) : Prop :=
  ∀ (α δ : algebraic_closure_Q_galois_stabilizer_arithmetic) [NumberField ℚ⟮α⟯], Module.finrank ℚ ℚ⟮α⟯ ≤ b → δ ∈ ℚ⟮α⟯ → δ ≠ 0 → IsIntegral ℤ δ →
    (∀ x ∈ R ((α, δ), b), ∃ A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, cover_structure b δ A ∧ cone_lift_structure x A) ∧
      ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, cover_structure b δ A → ∃ x ∈ R ((α, δ), b), cone_lift_structure x A

def computable_list_existence : Prop := (∃ _ : Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic, computable_add_mul_on_algebraic_closure) ∧ ∀ [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic], computable_add_mul_on_algebraic_closure →
  (elimination_height_bounds.height_bound_system → ∀ b, ∃ R, Computable R ∧ computable_integral_element_list R b) ∧
    (elimination_height_bounds.exists_computable_pair_relation_with_computability → ∃ R, Computable R ∧ ∀ b, computable_integral_element_list R b)

end matrix_quadratic_forms_2
