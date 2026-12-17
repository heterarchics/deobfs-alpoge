module
public import Proofs.gaussian_theta_galois_equivariance

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

theorem period_matrix_identity_simplification_gaussian_theta_transformations_3 : period_matrix_identity_simplification_gaussian_theta_transformations_2 := by
  intro g M L _ i τ
  simp only [evaluation_ideal_gaussian_theta_transformations_4, extended_vanishing_ideal, Equiv.refl_apply, one_mul]

end bounded_height_framework_2.gaussian_theta_transformations
