import Proofs.smooth_homogeneous_poly

namespace bounded_height_framework_2.D
open Polynomial

noncomputable def defining_polynomial_root_height_bounds_3 : (tangent_space_structure ℚ)[X] := X ^ 2 - C (MvPolynomial.X 0 ^ 6 - MvPolynomial.X 1 ^ 6)

def specialization_condition_root_height_bounds_3 : Prop := matrix_step_function_data_structure 3 2 defining_polynomial_root_height_bounds_3 1 0 0

end bounded_height_framework_2.D
