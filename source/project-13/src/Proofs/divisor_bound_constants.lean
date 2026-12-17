import Proofs.entropy_step_convolution
import Proofs.energy_entropy_approximation
import Proofs.sieve_constant_bounds

section

noncomputable section
namespace bounded_height_framework.E.gaussian_moment_pi_bound
open entropy_decomposition_determinant

theorem divisor_bound_from_constants {A : adelic_structure} (d : entropy_structure A) {C : ℝ} (hP : (3 + 4 * √fourth_moment_standard_gaussian) * Real.pi ≤ C)
    (hC : 16 * 90 + 416 ≤ C) : d.good_curve_structure C :=
  ⟨by linarith, pi_bound_implies_property_d d hP, E_lower_bound_96 d (by linarith), lower_bound_on_constant_C d (by linarith),
    star_bound_numeric_instance d (by linarith), star2_bound_numeric_instance d (by linarith),
        ninety_bound_implies_property_height_and_prime_bounds_3 d (by linarith),
    property_d_C_at_1856 d hC, property_at_186 d (by linarith), numeric_bound_corollary d (by linarith)⟩

end bounded_height_framework.E.gaussian_moment_pi_bound
