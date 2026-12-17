import Proofs.setup_implies_skeleton
import Proofs.combined_coverage_conclusion
import Proofs.valuation_chart_conclusion
import Proofs.local_ring_bundle_struct

namespace bounded_height_framework.scheme_height_bounds.Loc

open reduced_basis_valuation

theorem iterate_satisfies_property (k : main_prop_structure) (l : hyperelliptic_data_bundle) (v : Val.entropy_admissibility) : hypotheses :=
  have G : setup_hypotheses_bundle := ⟨k.def_X, k.combined_axioms, k.val_ev_dominated_by_const⟩
  have K := k.loc
  have W := k.form
  have sigma_fst_is_nat_fn := valuation_chart_existence.implication_chain_main_result_valuation_chart_existence G K (valuation_chart_existence.opaque_implication_chain_3 G K W)
  have st := valuation_chart_existence.main_implication_chain_4_valuation_chart_existence G K
  have ta := valuation_chart_existence.implication_chain_six_established G K W
  ⟨k, K, modular_action_structure.main_result_prop_g_implication G K.gaussSum K.valuation_implication K.coord K.factor, lattice_reduction_dimension_formula.main_result_46, sigma_fst_is_nat_fn,
    valuation_chart_existence.implication_chain G K (valuation_chart_existence.lattice_reduction_axioms_imply_adjoin_top_point_exists k.def_X) sigma_fst_is_nat_fn, valuation_chart_existence.finite_set_chart_nonempty_result, valuation_chart_existence.chart_splitting_property_holds_valuation_chart_existence,
    valuation_chart_existence.main_result_implication_chain_valuation_chart_existence G K sigma_fst_is_nat_fn (valuation_chart_existence.main_result_valuation_strict_bound_implies_valuation_chart_bound G K (valuation_chart_existence.valuation_strict_bound_from_setup_and_skeleton G K)),
    valuation_chart_existence.main_result_6 G K (valuation_chart_existence.implication_chain_trivial G K sigma_fst_is_nat_fn), valuation_chart_existence.implication_chain_one_holds G K,
    valuation_chart_existence.opaque_unconditional_implication_chain_result G K (valuation_chart_existence.opaque_implication_chain_nine G K ta (valuation_chart_existence.main_result_167 G K W st (valuation_chart_existence.main_result_interpolation_condition_implication G K ta)))
      (valuation_chart_existence.main_prop_implication_chain_10 K.skel) (valuation_chart_existence.prop_eleven_hypothesis_chain_result G K st (valuation_chart_existence.main_implication_chain_5_valuation_chart_existence G K)),
    l.rings, l.one, l.deg, l.mul, l.m_condition_existence_2, l.approximation_existence_with_valuation_bound, v⟩

end bounded_height_framework.scheme_height_bounds.Loc
