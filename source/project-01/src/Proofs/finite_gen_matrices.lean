import Proofs.bounded_integral_coefficients
import Proofs.integral_basis_quotient

theorem derivation_frame_existence.finite_generation_integral_matrices_assertion : derivation_frame_existence.finite_generation_integral_matrices := fun _ _ K _ _ S => derivation_frame_existence.bounded_approximation_properties_2.from_avg (S.integer K)
