module
public import Proofs.sieve_mass_height_bound
import Proofs.step_function_measure_bounds
import Proofs.padic_matrix_height_bounds_2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace entropy_structure
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)

theorem eventually_property_d_height_and_prime_bounds_9 : ∀ᶠ C in atTop, d.auxiliary_condition_height_and_prime_bounds C := by
  obtain ⟨C₀, hC₀⟩ := d.eventually_property_height_and_prime_bounds_6.exists
  filter_upwards [eventually_ge_atTop (C₀ + 96)] with C hC k E h₀
  exact ⟨padic_matrix_height_bounds.ratio_P_n_Nprime E, padic_matrix_height_bounds.local_term_nonneg_padic_matrix_height_bounds E, padic_matrix_height_bounds.sum_log_primes_refined_bound d E hC₀ hC h₀,
    fun u ℓ _ _ hu hoff fin hz => padic_matrix_height_bounds.aggregated_inequality d E ℓ h₀ hu hoff fin hz⟩

end entropy_structure
end entropy_decomposition_determinant
