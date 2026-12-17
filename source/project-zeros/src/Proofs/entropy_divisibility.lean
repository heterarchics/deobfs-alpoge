module

public import Proofs.gaussian_moment_step_bound
public import Proofs.subadditivity_large_constant
public import Proofs.prime_sum_log_bound_3
public import Proofs.entropy_energy_height_bound
public import Proofs.log_inequality_bounds
public import Proofs.degree_constant_bound
public import Proofs.bilinear_height_bound
public import Proofs.bilinear_height_log_bound
public import Proofs.bilinear_height_log_bound_2

@[expose] public section

namespace additive_combinatorics_sieve.entropy_admissibility

theorem divisibility_by_2000 : ∀ (A : entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3) (d : entropy_decomposition_determinant.entropy_structure A), d.good_curve_structure 2000 := fun _ d =>
  { nonneg := by norm_num
    scaled_cycle := degree_bound_from_pi_estimate d pi_times_coefficient_le_2000
    box := for_large_constant d (by norm_num)
    partitioned_height := main_result_bilinear_height_log_bound d (by norm_num)
    elliptic_height :=    d_property_at_large_C d (by norm_num)
    elliptic_height_decomp :=    property_d_for_large_C d (by norm_num)
    goodReduction := holds_for_C_ge_90_bilinear_height_log_bound_3 d (by norm_num)
    node := degree_constant_lower_bound d (by norm_num)
    local_contribution := d_property_for_large_C_bilinear_height_log_bound_3 d (by norm_num)
    descent_inequality_2 := d_property_for_large_C_bilinear_height_log_bound_2 d (by norm_num) }

end additive_combinatorics_sieve.entropy_admissibility
