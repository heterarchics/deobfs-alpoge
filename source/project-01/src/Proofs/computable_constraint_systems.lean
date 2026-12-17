import Proofs.affine_cover_height_bounds

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec NumberField IntermediateField

abbrev constraint_data_type : Type := List algebraic_closure_Q_galois_stabilizer_arithmetic × List (List (algebraic_closure_Q_galois_stabilizer_arithmetic × List ℕ))

def cone_lift_structure {K : field_structure_def} (x : constraint_data_type) (A : proper_integral_group_object_galois_stabilizer_arithmetic K) : Prop := (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
  ∃ c : affine_cover_data_matrix_quadratic_forms A.X (Fin x.1.length), c.lifts_to (0 : main_structure_unitary_approximation_setup A).additive_spec_hom_left_component x.1.get ∧
    ∀ y : Fin x.1.length → algebraic_closure_Q_galois_stabilizer_arithmetic, (∃ P : main_structure_unitary_approximation_setup A, c.lifts_to P.additive_spec_hom_left_component y) ↔
      y ≠ 0 ∧ ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0

def bounded_rank_property (b n : ℕ) {K : field_structure_def} (A : proper_integral_group_object_galois_stabilizer_arithmetic K) : Prop := dim A ≤ b ∧ ∀ (w : rule_entry K) (E : padic_data w), n < E.p → ramification_condition_ramification_uniformization A w

def lattice_function_correctness [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] (β : ℕ → ℕ) : Prop := ∃ R : algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ → List constraint_data_type, Computable R ∧
  ∀ (α : algebraic_closure_Q_galois_stabilizer_arithmetic) (n : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ n → Module.finrank ℚ ℚ⟮α⟯ ≤ min (β n) n → (discr ℚ⟮α⟯).natAbs ≤ n →
    (∀ x ∈ R (α, n), ∃ A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, bounded_rank_property (β n) n A ∧ cone_lift_structure x A) ∧
      ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, bounded_rank_property (β n) n A → ∃ x ∈ R (α, n), cone_lift_structure x A

def computable_add_mul_on_algebraic_closure [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] : Prop := (Computable₂ fun a b : algebraic_closure_Q_galois_stabilizer_arithmetic => a + b) ∧ Computable₂ fun a b : algebraic_closure_Q_galois_stabilizer_arithmetic => a * b

def main_computability_assumption : Prop := (∃ _ : Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic, computable_add_mul_on_algebraic_closure) ∧ ∀ [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic], computable_add_mul_on_algebraic_closure →
  (elimination_height_bounds.height_bound_system → ∀ b, lattice_function_correctness fun _ => b) ∧ (elimination_height_bounds.exists_computable_pair_relation_with_computability → lattice_function_correctness id)

end matrix_quadratic_forms_2
