import Proofs.symplectic_approximation
import Proofs.height_bound_ext
import Proofs.automorphic_height_descent
import Proofs.step_increment_descent
import Proofs.diophantine_approx_bound
import Proofs.ext_property_conclusion
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open matrix_quadratic_form_bounds theta_series_lie_algebra.height_bounds_and_theta_series_approximation theta_series_lie_algebra.lie_algebra_height_and_submodule
theorem ext_bound_basic_trace_field (E : Ext) (h0 : quotient_ker_one_minus_sigma_mod_range) (h1 : main_conjugation_result) (period_domain_implies_product_expansion : universal_product_expansion_holds) (nz : hypothesis_bundle_lie_algebra_height_and_submodule) : trace_field_statement := valuation_gauss_sum_transcendence.trace_field_degree_bound_under_diophantine_approximation nz E h0 h1 period_domain_implies_product_expansion (period_domain_axiom_implies_submodule_diophantine_bound E.fr.complexification_tensor_lift_2)
theorem ext_bound_extended_inductive_descent (E : Ext) (pair_descent : orbit_topology_axioms) (card_bound_2 : pair_product_compatibility_axioms) (g2 : composition_compatibility_prop_theta_series_lie_algebra) (h0 : quotient_ker_one_minus_sigma_mod_range) (h1 : main_conjugation_result) (period_domain_implies_product_expansion : universal_product_expansion_holds) (nz : hypothesis_bundle_lie_algebra_height_and_submodule) : inductive_height_descent_bound :=
  have combine_tori := instance_structure_compatibility_and_submodule_decomposition E card_bound_2 functor_property_preservation_holds slice_dimension_bound_from_span
  inductive_height_descent_bound_long_chain E g2 h0 (combined_hypotheses_implies_symplectic_equivalence E card_bound_2 (extension_implies_diophantine_approximation rational_approximation_bound_bounded_integer_lifts_and_rational_submodules E)) (automorphic_triple_product_bound_implication E symmetric_matrix_trace_ideal_bound_holds (period_domain_axiom_implies_submodule_diophantine_bound E.fr.complexification_tensor_lift_2) (ext_implies_lie_algebra_submodule_approximation rational_approximation_bound_bounded_integer_lifts_and_rational_submodules E) (valuation_gauss_sum_transcendence.prop_ext_implies_conjugation_compatibility E)) combine_tori
    (height_decomposition_bound_implication pair_descent card_bound_2 E secondary_implies_symplectic_equivalence combine_tori) (valuation_gauss_sum_transcendence.ext_implies_cohomological_dimension_growth_bound E h0 h1 period_domain_implies_product_expansion) (homogeneous_limit_heights.shifted_cohomological_bound_from_trace_field E h0 h1 symmetric_matrix_trace_ideal_bound_holds combine_tori (ext_bound_basic_trace_field E h0 h1 period_domain_implies_product_expansion nz))
    (prop_ext_implies_main_result_structure_compatibility_and_submodule_decomposition E pair_descent card_bound_2 slice_dimension_bound_from_span combine_tori)
theorem inductive_bound_transfer (E : Ext) (h0 : quotient_ker_one_minus_sigma_mod_range) (wt : flat_instance_indexed_norm_entropy_fiber) (entropy_bound_function : bilinear_evaluation_property) (card_bound_2 : pair_product_compatibility_axioms) (rc : uniform_bound_27) (gamma_existence_2 : height_or_bound_dichotomy) (d1 : submodule_floor_bound) (d2 : inductive_height_descent_bound)
    {j : ℕ} (hj : j ≤ 55) (lw : ∀ g M, good_triples_height.OpSubgroupStructure 8 g M → Lw g M)
    (block_to_move_alt : ∀ g M, good_triples_height.OpSubgroupStructure 8 g M → ∀ r R, good_triples_height.size_bound_condition_good_triples_height g r M R → algebraic_closure_interpolation_property g r M (approximation_growth_bounds.E j R)) : good_triples_height.main_bessel_function_bound := by
  intro g M lv r R amf_construction
  have hM : M ≤ R := (approximation_growth_bounds.E_geq_R_monotone_lower_bound 95 M).trans amf_construction.1
  have hR : approximation_growth_bounds.growth_param_conditions R := le_trans (Nat.le_add_left _ g) ((approximation_growth_bounds.E_geq_R_monotone_lower_bound 8 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans amf_construction.2
  have la : ∀ a ≤ g, good_triples_height.OpSubgroupStructure 8 a M := fun a ha =>
    ⟨lv.1, (Nat.factorial_dvd_factorial (approximation_growth_bounds.E_monotone 8 (Nat.add_le_add_right ha _))).trans lv.2⟩
  obtain ⟨c, quarter_min, h⟩ := bounded_index_existence E h0 wt entropy_bound_function card_bound_2 rc gamma_existence_2 d1 d2 (hR.E 55) (approximation_growth_bounds.le_R_implies_le_E _ ((Nat.le_add_left r g).trans amf_construction.2))
    (approximation_growth_bounds.le_R_implies_le_E _ hM) g (approximation_growth_bounds.le_R_implies_le_E _ hg) fun a ha => ⟨lw a M (la a ha), fun m n R₀ x y => block_to_move_alt a M (la a ha) r R
      ⟨amf_construction.1, (Nat.add_le_add_right ha r).trans amf_construction.2⟩ m n R₀ x ((approximation_growth_bounds.E_mono_left hj R).trans y)⟩
  rw [approximation_growth_bounds.E_add_cancel] at quarter_min h
  have b : approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness (198 * (g + 1)) (approximation_growth_bounds.E (71 + 55) R) ≤ approximation_growth_bounds.E 128 R := by
    have := approximation_growth_bounds.ultrafilter_prod (n := 2 * (g + 1)) (hR.E 126) (approximation_growth_bounds.approximate_function (k := 125) hR (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card)))
    rwa [approximation_growth_bounds.E_add_cancel, ← mul_assoc] at this
  refine ⟨c, approximation_growth_bounds.up (quarter_min.trans b), fun A A2 R' l1 choice_q_H_pi_bound 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  obtain ⟨B, le_power_sum_bound, h⟩ := h A A2
  obtain ⟨r1, r2⟩ := h 𝔲 T T' k y y' hu hT hT'
  refine ⟨r1.imp_left fun w => wt_monotone w (fun _ x => ⟨x, trivial⟩) le_rfl,
    r2.imp (fun w => wt_monotone w (fun _ x => ⟨x.1, trivial, x.2⟩) le_rfl) fun w => nat_relation_monotone_in_bound w (le_power_sum_bound.trans ?_)⟩
  have x1 := b.trans (approximation_growth_bounds.E_monotone 128 l1)
  have c0_prime_bound := Nat.ceil_le.2 choice_q_H_pi_bound
  have := approximation_growth_bounds.E_monotone 31 (approximation_growth_bounds.approximate_function (k := 128) (hR.mono l1) ((approximation_growth_bounds.Le.le_of_le_R x1).add (approximation_growth_bounds.Le.mu_applied_to_base c0_prime_bound)))
  rw [approximation_growth_bounds.E_add_cancel] at this
  exact approximation_growth_bounds.up this
end theta_series_lie_algebra.derivation_eval_structure
