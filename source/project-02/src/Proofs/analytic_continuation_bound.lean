import Proofs.meromorphic_germ_field
import Proofs.valuation_ring_uniformizer
import Proofs.germ_power_surjectivity
import Proofs.root_scaling_separability
import Proofs.analytic_continuation
import Proofs.polynomial_map_injectivity
import Proofs.cone_germ_deformation
import Proofs.ring_hom_complex_map_preservation
import Proofs.curve_map_evaluation
import Proofs.ultrametric_valuation
import Proofs.cochain_map_equivalence
import Proofs.valuation_subring_lifting
import Proofs.valuation_power_approximation

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem

theorem seq_elem : valuation_subring_axioms where
  over_valuation_subring := meromorphic_germ_field
  manifold_implies := chart_section_properties
  nonvanishing_implies_approx := germ_power_surjectivity
  imp_chain_to_main := polynomial_root_scaling
  lattice_approximation_2 := analytic_continuation_punctured
  hahn_liftability := polynomial_map_injectivity
  main_implication_15 := cone_map_germ_extension
  field_prop := ring_hom_map_preservation
  triple_from_pair := curve_map_evaluation
  size := ultrametric_approximation_valuation
  h_step_bound_impl := cochain_module_instance
  implies_int_closed := valuation_subring_lifting
  analytic_continuation_from_axioms := valuation_power_properties

theorem analytic_continuation_from_axioms (curve_decomposition_on_zero_set : admissible_axioms) (cells : coefficient_bundle.pair_with_step_bound) (roots : root_continuation_monodromy.root_continuity_axiom) (puiseux_root_resolution_theorem : root_continuation_monodromy.puiseux_root_resolution) :
    height_bound_via_log_differences := main_conclusion_from_structure_germ_structure_main_theorem curve_decomposition_on_zero_set cells roots puiseux_root_resolution_theorem seq_elem

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem
