module

public import Proofs.elliptic_mass_height
import Proofs.padic_val_energy_bounds
import Proofs.padic_matrix_height_bounds_2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace entropy_structure
variable {A : adelic_structure} (d : entropy_structure A)

theorem eventually_property_d_height_and_prime_bounds_2 : ∀ᶠ C in atTop, d.auxiliary_condition_height_and_prime_bounds C := by
  obtain ⟨C₀, hC₀⟩ := d.eventually_sieve_decomposition.exists
  filter_upwards [eventually_ge_atTop (C₀ + 96)] with C hC k E h₀
  exact ⟨padic_matrix_height_bounds.prime_sum_coefficient E, padic_matrix_height_bounds.prime_sum_coefficient_nonneg E, padic_matrix_height_bounds.prime_log_sum_refined_bound d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => padic_matrix_height_bounds.padic_val_mass_inequality d E ℓ h₀ hu hoff fin hz⟩

end entropy_structure
end entropy_decomposition_determinant
