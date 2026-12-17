import Proofs.galois_stabilizer_arithmetic
import Proofs.empty_module_placeholder_2

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec

def bounded_torsion_points_matrix_quadratic_forms_2 (g d t : ℕ) : Prop := ∀ (K : field_structure_def) [NumberField K] (A : proper_integral_group_object_galois_stabilizer_arithmetic K), Module.finrank ℚ K ≤ d →
  dim A ≤ g → {P : valuation_ring_structure A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤ t ∧
    {P : main_structure_unitary_approximation_setup A | IsOfFinAddOrder P ∧ ∀ s : stabilizer_of_intermediate_field K, s • P = P}.encard ≤ t

def effective_torsion_bound_conjecture_matrix_quadratic_forms_3 : Prop := (elimination_height_bounds.height_bound_system → ∀ g d, ∃ t, bounded_torsion_points_matrix_quadratic_forms_2 g d t) ∧
  (elimination_height_bounds.exists_computable_pair_relation_with_computability → ∃ t : ℕ → ℕ → ℕ, Computable₂ t ∧ ∀ g d, bounded_torsion_points_matrix_quadratic_forms_2 g d (t g d))

end matrix_quadratic_forms_2
