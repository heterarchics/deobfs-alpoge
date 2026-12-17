import Proofs.bounded_coeff_dependence
import Proofs.monomial_degree_integral_bounds

set_option autoImplicit false
namespace derivation_frame_existence.primcodable_structure

theorem base_hypotheses_imply_main_result : ideal_power_membership_bound_computable_height_bounds_4 := fun n e L _ P he hP h i => by
  simpa only [Fintype.card_fin] using D_at_least_one.prop_holds he P hP h i

end derivation_frame_existence.primcodable_structure
