import Proofs.theta_series_height_bound

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec elimination_height_bounds

def multiplicative_bound_property_matrix_quadratic_forms : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, k ≠ 0 → ∃ D A, bounded_height_point_with_matrix g M d k D A

def shafarevich_tate_condition : Prop := ∀ (K : field_structure_def) (X : proper_integral_group_object_galois_stabilizer_arithmetic K) (σ : K →+* ℂ),
  ∃ (U : _) (t : Fin (dim X) → _) (u : _ →+ valuation_ring_structure X σ), schematization_data (U := U) t u

def main_conjecture_hypothesis : Prop := shafarevich_tate_condition ∧
  (height_bound_system → height_bound_exists_for_dim ∧ multiplicative_bound_property_matrix_quadratic_forms ∧ ∀ g d, computable_height_bound_with_aux_matrices fun g' d' => g' = g ∧ d' ≤ d) ∧
    (exists_computable_pair_relation_with_computability → computable_height_bound_exists_matrix_quadratic_forms_3 ∧ (computable_height_bound_with_aux_matrices fun _ _ => True) ∧ computable_height_bound_with_nonsingular_matrix)

end matrix_quadratic_forms_2
