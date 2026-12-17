module
public import Proofs.sieve_mass_height_bound
import Proofs.degree_sieve_bound

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace entropy_structure
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)

theorem eventually_property_d_height_and_prime_bounds_3 : ∀ᶠ C in atTop, d.node_condition C := by
  obtain ⟨C₀, indicator_nnreal_module_map_teichmuller, h₀⟩ := (d.eventually_property_height_and_prime_bounds_6.and (eventually_ge_atTop (0 : ℝ))).exists
  filter_upwards [eventually_ge_atTop (16 * C₀ + 416)] with C hC k E p hp
  exact ⟨matroid_structure_entropy_decomposition_determinant_3.mass_evaluation_preserves_property E.tomatrix_step_function_data_structure E.fin (sieve_approximation_bounds.nonvanishing_mod_p_eventually ℚ hp),
    sieve_approximation_bounds.degree_bound_with_error_terms d E h₀ indicator_nnreal_module_map_teichmuller hC hp⟩

end entropy_structure
end entropy_decomposition_determinant
