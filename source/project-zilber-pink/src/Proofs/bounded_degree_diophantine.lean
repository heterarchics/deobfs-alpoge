import Proofs.good_triples_height
import Proofs.lie_subalgebra_bounded_degree
set_option autoImplicit false
noncomputable section
namespace good_triples_height.L
open matrix_quadratic_form_bounds theta_series_lie_algebra
open approximation_growth_bounds (E)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions ht family_of_points lie_subalgebra_construction)
def bounded_degree_bound_diophantine_approximation_bounds_2 : Prop := ∀ g M, OpSubgroupStructure 7 g M → ∀ r R, size_bound_condition_good_triples_height g r M R → ∀ (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y, family_of_points M T k y →
  ∃ N : ℕ, spectral_gap_data (lie_subalgebra_construction ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ E 40 R
end good_triples_height.L
