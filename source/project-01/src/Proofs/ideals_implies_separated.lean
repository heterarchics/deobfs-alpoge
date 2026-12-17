import Proofs.diophantine_axiom_framework
import Proofs.gl_scaling_invariance

set_option autoImplicit false
namespace ideal_saturation_main_theorems

theorem product_of_ideals_implies_separated : diophantine_hypotheses → valuation_axiom_system → flat_implies_good_prime_chain → most_zeros_in_height_bound → valuation_scalar_bound → separates_points_by_algebra_maps := fun k => gl_scaling_invariance.from_avg k.subst k.sat k.move k.gl_action_preserves_val

end ideal_saturation_main_theorems
