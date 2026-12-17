import Proofs.cone_property_axioms
import Proofs.function_field_scheme_props
import Proofs.artin_schreier_slope
import Proofs.etale_quotient_derivations
import Proofs.scheme_pullback_smooth
import Proofs.dedekind_fiber_flatness
import Proofs.quadric_ring_quotient
import Proofs.spec_map_ideal_comap
import Proofs.scheme_fiber_structure
import Proofs.spec_integral_lifting
import Proofs.scheme_height_properties
import Proofs.integral_formal_smoothness
import Proofs.dvr_irreducible_elements

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties

theorem lemma_k_prop_a (k : main_prop_structure) : valuation_order_characterization_extended_scheme_height_properties := prop_a10_holds k unramified_derivation_lifts main_result_246

theorem lemma_k_prop_b (k : main_prop_structure) : derivation_existence_conjecture :=
  main_result_263 k.theorem_placeholder (lift_preserves_integral_alias k) (kaehler_smoothness_stalks k.theorem_placeholder (lift_preserves_integral_alias k)) unramified_derivation_lifts (trivial_proposition_a8 k) main_result_246


theorem lemma_k_prop_c (k : main_prop_structure) : integrality_cardinality_equivalence :=
  main_prop_a11_implication k (lift_preserves_integral_alias k) (main_result_193 k (lift_preserves_integral_alias k)) (lemma_k_prop_b k) (spec_map_residue_field_lifting k.theorem_placeholder (lift_preserves_integral_alias k) (lemma_k_prop_b k))

theorem lemma_k_prop_d (k : main_prop_structure) : height_one_spectrum_properties := main_prop_a12_result k (lift_preserves_integral_alias k) (main_result_193 k (lift_preserves_integral_alias k)) (lemma_k_prop_b k)
  (spec_map_residue_field_lifting k.theorem_placeholder (lift_preserves_integral_alias k) (lemma_k_prop_b k)) (prop_implication_chain_1_holds k) (lemma_k_prop_a k) (lemma_k_prop_c k)

theorem lemma_k_prop_e (k : main_prop_structure) : height_lower_bound_via_morphism := prop_a13_unconditionally_holds (lemma_k_prop_b k) (lemma_k_prop_d k)
  (section_conclusion k.theorem_placeholder (lift_preserves_integral_alias k) (kaehler_smoothness_stalks k.theorem_placeholder (lift_preserves_integral_alias k)) (prop_implication_chain_1_holds k))

theorem lemma_k_prop_f (k : main_prop_structure) : bound_implies_height_implication := implies_extended_scheme_height_properties_2 (cone_property_4_height_inequality_with_log_term k) (cone_property_5_genus_rank_formula k) (lemma_k_prop_d k) (lemma_k_prop_e k)

theorem lemma_k_prop_g (k : main_prop_structure) : main_conjunction_of_properties_extended_scheme_height_properties := implies_extended_scheme_height_properties_3 (lemma_k_prop_f k) (lemma_k_prop_d k)

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
