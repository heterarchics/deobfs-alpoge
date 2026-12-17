import Proofs.valuation_preserving_extension
import Proofs.integer_inverse_pair

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.P


theorem sub_fin_succ (to_onnf_abbrev : axiom_set_for_main_theorem) (approx_norm : cross_sum_definition) (ge : adjoin_closure_property) (ja : transfer_data_property) (le : subring_containment_property) (pb : frobenius_kernel_criterion_derivations_valuations_frobenius_3) (fiber_norm_scaling : m_def_14) :
    good_point_characterization_derivations_valuations_frobenius ∧ composition_compatibility ∧ triple_iterated_tower_condition ∧ ring_closure_property ∧ is_bounded_degree_poly_eval ∧ jacobian_existence_property ∧ homogeneous_polynomial_ratio_decomposition ∧ lift_decomposition_property ∧ commuting_product_pth_power_condition ∧ extension_step_statement :=
  have a := inj ge
  have b := triple_iteration_growth to_onnf_abbrev approx_norm ge ja le
  have c := property_transfer_ja_pb ja pb
  have d := factorization_exponent_stability_result c pb (tower_existence_from_integrality c fiber_norm_scaling)
  ⟨a, swap_sum_components a, b, at_4 approx_norm le, lie_ideal_is_full approx_norm le b (at_4 approx_norm le), c, tower_existence_from_integrality c fiber_norm_scaling, d, good_point_to_commuting_product_pth_power a (swap_sum_components a) c, min_gap_nnreal a (swap_sum_components a) (good_point_to_commuting_product_pth_power a (swap_sum_components a) c) d⟩

end almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
