module

public import Proofs.entropy_step_convolution
public import Proofs.energy_approximation_bounds
public import Proofs.bound_propagation_sieve

@[expose] public section

noncomputable section
namespace bounded_height_framework.E.gaussian_moment_pi_bound
open entropy_decomposition_determinant

theorem abelian_variety_bound {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {C : ℝ} (hP : (3 + 4 * √fourth_moment_standard_gaussian) * Real.pi ≤ C)
    (hC : 16 * 90 + 416 ≤ C) : d.good_curve_structure C :=
  ⟨by linarith, E_lower_bound_with_sqrt2_pi d hP, E_lower_bound_96 d (by linarith), constant_upgrade_numeric d (by linarith),
    property_d_holds_for_specific_C d (by linarith), energy_bound_lower_threshold d (by linarith), E_lower_bound_90_alt2 d (by linarith),
    bound_propagation_concrete d hC, bound_propagation_concrete_96 d (by linarith), combined_bound_concrete d (by linarith)⟩

end bounded_height_framework.E.gaussian_moment_pi_bound
