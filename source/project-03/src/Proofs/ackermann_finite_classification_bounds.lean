import Proofs.irreducibility_criterion
import Proofs.constructible_set_curve_property

namespace bounded_height_framework.smooth_proper_integral_curve
open recursive_bound_theorems.ramsey_tower_bound

theorem ackermann_growth_property : height_one_spectrum_bound_property fun b => ack 28 (b + 5) := sequence_property_from_growth_bound conjunction_x fun _ d two => ackermann_bound_satisfies_property two d

theorem finite_classification_result : finite_classification := conjecture_implication conjunction_x ramsey_main_result

theorem plane_genus_iff : irreducibility_criterion_prop := constructible_set_zero_set_cardinality_bound conjunction_x

end bounded_height_framework.smooth_proper_integral_curve
