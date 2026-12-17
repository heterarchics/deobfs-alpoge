import Proofs.cohomological_bound_hypotheses
import Proofs.galois_centralizer_transfer

set_option autoImplicit false
namespace cohomological_bound_hypotheses
open almost_complex_lattice_automorphic

def iterated_tower_bounds : Prop := ∀ _ : Unit, def_maximal_existence
theorem auxiliary_main (h : prime_ideal_covering_property.main_conclusion_prop_bounded_degree_galois_centralizer) (field_special_element_in_closure : F.special_element_in_closure) (ch : E.arc_relation_property) (pl : diophantine_valuation_approximation.arith_frob_at_existence) (en : Top.reduction_existence) (sigma_is_unit : expressible_by_small_shifted_circuit.good_point_implies_valuation) (S : zeta_measure_structure) (env : filtration_structure_module_map_teichmuller_2.uniform_liftability S) : iterated_tower_bounds :=
  fun _ => prime_ideal_covering_property.top h field_special_element_in_closure ch pl en sigma_is_unit ⟨S, env⟩

end cohomological_bound_hypotheses
