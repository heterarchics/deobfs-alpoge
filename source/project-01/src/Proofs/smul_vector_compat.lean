module
public import Proofs.galois_descent_chain

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

theorem smul_vector_compatibility_gaussian_theta_transformations_3 : smul_vector_compatibility_gaussian_theta_transformations_2 := by
  intro g L K _ _ _ m c hc
  change ((algebraMap L m.ring c * m.coeff : m.ring) : K) • _ = algebraMap L K c • m.eval_2
  rw [transcendence_basis_data_gaussian_theta_transformations.eval_2, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, mul_smul]
  rfl

end bounded_height_framework_2.gaussian_theta_transformations
