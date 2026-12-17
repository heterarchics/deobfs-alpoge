import Proofs.diophantine_axiom_framework
import Proofs.valuation_subring_ideals

set_option autoImplicit false
namespace ideal_saturation_main_theorems

theorem field_extension_ideal_axioms_imply_integral_span : field_extension_ideal_axioms → integral_span := fun _ _ K L _ _ _ O O' f I h => valuation_ideal_bounds.orbit_set_is_closed (algebraMap K L) O O' f I h

end ideal_saturation_main_theorems
