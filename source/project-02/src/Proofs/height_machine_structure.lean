import Proofs.dependent_boundedness_bound
import Proofs.dependent_bound_bundle
import Proofs.iterated_exp_valuation
import Proofs.opaque_main_theorem
import Proofs.conditional_pair_implication
import Proofs.arith_geom_context
import Proofs.scheme_height_implication_chain
import Proofs.opaque_valuation_chain

namespace bounded_height_framework.scheme_height_bounds

open reduced_basis_valuation main_approximation_theorem

structure geometric_structure_bundle : Prop where
  height_inequality_three_ch_top_times_B : height_inequality_statement_scheme_height_bounds
  line : main_prop_structure → hyperelliptic_data_bundle
  inter : main_prop_structure → hyperelliptic_data_bundle → existence_of_bilinear_form_scheme_height_bounds
  adelic_gauge_prop : main_prop_structure → height_inequality_statement_scheme_height_bounds → existence_of_module_approximation ∧ main_inequality_scheme_height_bounds
  sheaf : main_prop_structure → hyperelliptic_data_bundle → valuation_algebraic_dependence_2.algebraic_dependence_criterion_valuation_algebraic_dependence_2 → existence_of_bilinear_form_scheme_height_bounds → existence_of_module_approximation → main_inequality_scheme_height_bounds → valuation_data_structure_transcendence_setup
  val : conjecture_bundle_reduced_basis_valuation → derivation_extension_and_trace → counting_bound_axioms.algebraic_valuation_extension → counting_bound_axioms.kappa_formula_for_linear_shift → Val.entropy_admissibility
  cert : Loc.hypotheses → modular_action_structure

structure height_machine_structure_scheme_height_bounds_3 : Prop where
  place : main_hypotheses_bundle_main_approximation_theorem
  to_main_hyp_two : main_hypotheses_bundle_main_approximation_theorem → main_theorem_hypotheses_bundle_main_approximation_theorem_2
  frame_extension : conjecture_bundle_reduced_basis_valuation → main_hypotheses_bundle_main_approximation_theorem → Val.entropy_admissibility → main_theorem_hypotheses_bundle_main_approximation_theorem_2 → frame_extension_data_bundle
  core : conjecture_bundle_reduced_basis_valuation → main_hypotheses_bundle_main_approximation_theorem → main_theorem_hypotheses_bundle_main_approximation_theorem_2 → frame_extension_data_bundle → main_approximation_theorem.Core
  term : combined_axioms_bundle → counting_bound_axioms.algebraic_valuation_extension → Val.entropy_admissibility → main_hypotheses_bundle_main_approximation_theorem → definable_field_height_frame.Dual → binary_tree.entropy_admissibility
  lift_to_QD : conjecture_bundle_reduced_basis_valuation → counting_bound_axioms.kappa_formula_for_linear_shift → Val.entropy_admissibility → ultraproduct_transfer_framework.entropy_admissibility
  data : main_prop_structure → coordinate_jacobian_bound → Val.entropy_admissibility → main_hypotheses_bundle_main_approximation_theorem → binary_tree.entropy_admissibility → ultraproduct_transfer_framework.entropy_admissibility → modular_action_structure → valuation_data_structure_transcendence_setup → galois_scheme_definitions ∧ main_conjecture_statement_scheme_height_bounds_3
  relation_subgroup : main_hypotheses_bundle_main_approximation_theorem → main_theorem_hypotheses_bundle_main_approximation_theorem_2 → main_approximation_theorem.bundled_prop_structure_with_evaluation_and_reduction → main_approximation_theorem.Core → derivation_nondegeneracy →
    (galois_scheme_definitions → main_height_bound_scheme_height_bounds) ∧ (main_conjecture_statement_scheme_height_bounds_3 → uniform_height_bound_statement_scheme_height_bounds)

theorem geometric_structure_bundle.f_is_additive (g : geometric_structure_bundle) (k : main_prop_structure) : Val.entropy_admissibility := g.val k.def_X k.pairing k.alg_val_extension k.kappa_formula

theorem geometric_structure_bundle.instance_schanuel_main_4 (g : geometric_structure_bundle) (k : main_prop_structure) (s : valuation_algebraic_dependence_2.algebraic_dependence_criterion_valuation_algebraic_dependence_2) : valuation_data_structure_transcendence_setup :=
  g.sheaf k (g.line k) s (g.inter k (g.line k)) (g.adelic_gauge_prop k g.height_inequality_three_ch_top_times_B).1 (g.adelic_gauge_prop k g.height_inequality_three_ch_top_times_B).2

theorem chain_property (g : geometric_structure_bundle) (a : height_machine_structure_scheme_height_bounds_3) (k : main_prop_structure) (n : coordinate_jacobian_bound) (u : definable_field_height_frame.Dual) (s : valuation_algebraic_dependence_2.algebraic_dependence_criterion_valuation_algebraic_dependence_2)
    (d : derivation_nondegeneracy) : main_height_bound_scheme_height_bounds ∧ uniform_height_bound_statement_scheme_height_bounds :=
  have v := g.f_is_additive k
  have m := a.to_main_hyp_two a.place
  have c := a.frame_extension k.def_X a.place v m
  have r := a.data k n v a.place (a.term k.combined_axioms k.alg_val_extension v a.place u) (a.lift_to_QD k.def_X k.kappa_formula v)
    (g.cert (Loc.iterate_satisfies_property k (g.line k) v)) (g.instance_schanuel_main_4 k s)
  have e := a.relation_subgroup a.place m c.form (a.core k.def_X a.place m c) d
  ⟨e.1 r.1, e.2 r.2⟩

end bounded_height_framework.scheme_height_bounds
