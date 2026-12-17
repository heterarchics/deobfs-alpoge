import Proofs.entropy_step_convolution
import Proofs.partition_degree_bounds
import Proofs.diophantine_approx_bounds

section

noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_degree_bounds.gaussian_diophantine_bounds
open entropy_decomposition_determinant

theorem diophantine_approximation_bound_gaussian_diophantine_bounds {A : adelic_structure} (d : entropy_structure A) {C : ℝ} (hP : (3 + 4 * √fourth_moment_standard_gaussian) * Real.pi ≤ C)
    (hC : 16 * 90 + 416 ≤ C) : d.good_curve_structure C :=
  ⟨by linarith, property_d_under_pi_bound d hP, property_d_under_96_bound d (by linarith), concrete_constant_bound d (by linarith),
    numeric_instance_diophantine_approx_constants_2 d (by linarith), numeric_instance_diophantine_approx_constants_3 d (by linarith), property_d_under_90_bound_c d
                                                                      (by linarith),
    diophantine_approx_bound_C90 d hC, diophantine_approx_bound_90_plus_96 d (by linarith), diophantine_approx_combined_concrete d (by linarith)⟩

end multivariate_polynomial_homogeneous.gaussian_degree_bounds.gaussian_diophantine_bounds
