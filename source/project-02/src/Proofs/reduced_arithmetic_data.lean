import Proofs.constrained_solution_lattice

namespace bounded_height_framework.reduced_basis_valuation

structure lattice_reduction_axioms_reduced_basis_valuation : Prop where
  def_X : conjecture_bundle_reduced_basis_valuation
  combined_axioms : conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle
  valuation_approximation_4 : conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → valuation_approximation_main_reduced_basis_valuation
  loc : setup_hypotheses_bundle → skeleton_structure
  triple_from_pair : setup_hypotheses_bundle → skeleton_structure → bundled_prop_structure_with_evaluation_and_reduction ∧ (combined_coverage_property → valuation_growth_and_submultiplicativity)
  multi_block_zeta : setup_hypotheses_bundle → skeleton_structure → bundled_prop_structure_with_evaluation_and_reduction → main_structure_reduced_basis_valuation ∧ approximation_refinement_reduced_basis_valuation ∧ (def_derivation_height_main_2 → combined_coverage_property → frame_existence_property_reduced_basis_valuation)
  nodal : setup_hypotheses_bundle → skeleton_structure → bundled_prop_structure_with_evaluation_and_reduction → main_structure_reduced_basis_valuation → def_derivation_height_main_2 ∧ combined_coverage_property
  trace : conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → main_structure_reduced_basis_valuation → differential_operator_structure → finite_rank_formula → valuation_growth_and_submultiplicativity → combined_coverage_property → frame_existence_property_reduced_basis_valuation →
    derivation_extension_and_trace ∧ divisibility_condition_artin_hasse_witt_product ∧ sublevel_set_inclusion ∧ delta_function_and_lacunary_formula
  height : conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → main_structure_reduced_basis_valuation → differential_operator_structure → valuation_growth_and_submultiplicativity → frame_existence_property_reduced_basis_valuation → delta_function_and_lacunary_formula → nonnegativity_and_upper_bound
  val_ev_dominated_by_const : conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → main_structure_reduced_basis_valuation → approximation_refinement_reduced_basis_valuation → differential_operator_structure → valuation_growth_and_submultiplicativity → derivation_extension_and_trace → delta_function_and_lacunary_formula → nonnegativity_and_upper_bound → power_condition
  age : conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → main_structure_reduced_basis_valuation → def_derivation_height_main_2 → frame_existence_property_reduced_basis_valuation → differential_operator_structure → valuation_growth_and_submultiplicativity → derivation_extension_and_trace → sublevel_set_inclusion →
    divisibility_condition_artin_hasse_witt_product → delta_function_and_lacunary_formula → nonnegativity_and_upper_bound → power_condition → bounded_depth_valuation_condition
  pair : conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → valuation_growth_and_submultiplicativity → derivation_extension_and_trace → nonnegativity_and_upper_bound → bounded_depth_valuation_condition → Core
  field : conjecture_bundle_reduced_basis_valuation → derivation_extension_and_trace → (Core → height_bounded_by) ∧ canonical_field_finitely_generated_bound ∧ exists_shimura_data_for_all_genus

structure reduced_arithmetic_data : Prop where
  bound : height_bounded_by
  finitely_generated_bound : canonical_field_finitely_generated_bound
  exists_shimura_data : exists_shimura_data_for_all_genus
  upper_range_set_is_closed : frame_existence_property_reduced_basis_valuation
  connected : def_derivation_height_main_2
  flatten_triple_indexed_function : valuation_growth_and_submultiplicativity
  pairing : derivation_extension_and_trace
  delta_lacunary_formula : delta_function_and_lacunary_formula
  positivity : nonnegativity_and_upper_bound
  slope : power_condition
  triple_from_pair : differential_operator_structure
  finite_rank_formula_2 : finite_rank_formula
  model : main_structure_reduced_basis_valuation
  nodal : combined_coverage_property

theorem lattice_reduction_axioms_reduced_basis_valuation.full_implies_reduced (h : lattice_reduction_axioms_reduced_basis_valuation) : reduced_arithmetic_data :=
  have c := h.def_X
  have a := h.combined_axioms c
  have G : setup_hypotheses_bundle := ⟨c, a, h.valuation_approximation_4 c a⟩
  have K := h.loc G
  have W := (h.triple_from_pair G K).1
  have S := h.multi_block_zeta G K W
  have n := h.nodal G K W S.1
  have b := (h.triple_from_pair G K).2 n.2
  have s := S.2.2 n.1 n.2
  have t := h.trace c a S.1 W.triple_from_pair W.finite_rank_formula_2 b n.2 s
  have p := h.height c a S.1 W.triple_from_pair b s t.2.2.2
  have l := h.val_ev_dominated_by_const c a S.1 S.2.1 W.triple_from_pair b t.1 t.2.2.2 p
  have f := h.field c t.1
  ⟨f.1 (h.pair c a b t.1 p (h.age c a S.1 n.1 s W.triple_from_pair b t.1 t.2.2.1 t.2.1 t.2.2.2 p l)), f.2.1, f.2.2, s, n.1, b,
    t.1, t.2.2.2, p, l, W.triple_from_pair, W.finite_rank_formula_2, S.1, n.2⟩

end bounded_height_framework.reduced_basis_valuation
