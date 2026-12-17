module

public import Proofs.elliptic_mass_height
import Proofs.degree_error_decomposition

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace entropy_structure
variable {A : adelic_structure} (d : entropy_structure A)

theorem eventually_satisfies_property_at_top : ∀ᶠ C in atTop, d.node_condition C := by
  obtain ⟨C₀, h₀, indicator_nnreal_module_map_teichmuller⟩ := ((eventually_ge_atTop 0).and d.eventually_sieve_decomposition).exists
  filter_upwards [eventually_ge_atTop (16 * C₀ + 416)] with C hC k E p hp
  exact ⟨adelic_structure.mass_le_height_of_rational_point E.tomatrix_step_function_data_structure E.fin (sieve_approximation_bounds.nonzero_mod_p_eventually ℚ hp), sieve_approximation_bounds.degree_and_error_decomposition d E h₀ indicator_nnreal_module_map_teichmuller hC hp⟩

end entropy_structure
end entropy_decomposition_determinant
