import Proofs.lie_algebra_height_bounds
import Proofs.orthogonal_complement_height
import Proofs.lie_algebra_height_bound_2
import Proofs.bounded_degree_diophantine
import Proofs.parameter_relation_monotone
import Proofs.symplectic_approximation
import Proofs.height_bound_ext
import Proofs.iterated_shift_divisibility_bounds
import Proofs.gauss_sum_symplectic_decomp
import Proofs.ext_lie_algebra_property
set_option autoImplicit false
noncomputable section
namespace good_triples_height.L
open matrix_quadratic_form_bounds theta_series_lie_algebra theta_series_lie_algebra.lie_algebra_height_and_submodule
theorem submodule_growth_bound_under_residue_type (h : composite_structure) : height_bounds_and_theta_series_approximation.submodule_growth_bound_height_bounds_and_theta_series_approximation := I.main_composite_theorem_weighted_valuation_and_theta_function h.h0 h.h1 valuation_gauss_sum_transcendence.height_function_with_bounded_exponent_exists I.witt_trunc_lift h.nz
theorem number_field_norm_bound_under_residue_type (x : Ext) (h : composite_structure) : number_field_norm_bound_lie_algebra_height_and_submodule :=
  have ratio_sequence := orthogonal_complement_main.rational_orthogonal_complement_bound_orthogonal_complement_main pade_approximation_main.linear_systems_implies_symplectic_idempotent
  long_chain_result_2 x h.h0 h.h1 (valuation_gauss_sum_transcendence.ext_implies_cohomological_dimension_growth_bound x h.h0 h.h1 h.period_domain_implies_product_expansion) (height_axioms_and_bounds.height_axioms_imply_replicate_bound h.h0) (valuation_gauss_sum_transcendence.trace_field_degree_bound_under_diophantine_approximation h.nz x h.h0 h.h1 h.period_domain_implies_product_expansion (derivation_eval_structure.period_domain_axiom_implies_submodule_diophantine_bound x.fr.complexification_tensor_lift_2))
    (matrix_entry_bounds_2.property_from_matrix_entry_bounds ratio_sequence) (ext_element_satisfies_normalizer_membership x) (ext_lie_algebra_height_and_submodule x) (lie_subalgebra_height_composition pade_approximation_main.linear_systems_implies_symplectic_idempotent x.weight_div_mul_left.1 x.weight_div_mul_left.2.1) (long_chain_of_hypotheses x h.h0 h.h1 (submodule_growth_bound_under_residue_type h) h.period_domain_implies_product_expansion rational_submodule_span_bound_lie_algebra_height_and_submodule_3 h.pt
      (diagonal_nonzero_weight_equal (bilinear_form_shift_operator.factorial_le_f bilinear_form_shift_operator.hypothesis_implication_opaque)) (standard_submodule_bound_lie_algebra_height_and_submodule_3 h.h0 h.h1 (submodule_growth_bound_under_residue_type h) h.shift_two h.nz h.pow_four_le_two_pow (approximation_to_algebraic_relation_lie_algebra_height_and_submodule_3 h.h1 h.p1 h.q_bracket_bound) h.ev_negation_identity)
      (frame_result_1 x.fr approximation_growth_bounds.lie_algebra_divisibility_approximation_growth_bounds_3) (ext_implies_result x) (orthogonal_approximation_stability.orthogonal_complement_integral_approximation x.fr.analytic_coord_subalg ratio_sequence))
theorem combined_bound_conditions_under_galois (go : main_prop_statement_good_triples_height) {g M : ℕ} (l : OpSubgroupStructure 6 g M) : combined_bound_conditions g M (approximation_growth_bounds.E 95 M) :=
  ⟨(go g M l).pure.1.1, (go g M l).low, ⟨_, _, (go g M l).good⟩,
    _, _, (go g _ (l.divisibility_lift_from_elements (pow_pos l.1 2) (dvd_pow_self M two_ne_zero))).good⟩
theorem galois_bounded_degree_bound_instance (x : Ext) (h : composite_structure) (go : main_prop_statement_good_triples_height) : bounded_degree_bound_diophantine_approximation_bounds_2 := by
  intro g M l r R amf_construction T k _ y hy
  obtain ⟨c, b, lc⟩ := number_field_norm_bound_under_residue_type x h g M _ (combined_bound_conditions_under_galois go (l.mono (by norm_num) le_rfl)) r R amf_construction.1 ((Nat.le_add_left r g).trans amf_construction.2)
  refine (lc T k y hy).imp fun N a => ⟨a.1, a.2.trans (pow_le_pow_right₀ ?_ (approximation_growth_bounds.up b))⟩
  have : 0 ≤ height_bounds_and_theta_series_approximation.ht y := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
theorem bounded_degree_property_under_ext_galois (x : Ext) (h : composite_structure) (go : main_prop_statement_good_triples_height) {g M : ℕ} (l : OpSubgroupStructure 6 g M) : height_bounds_and_theta_series_approximation.bounded_degree_property_height_bounds_and_theta_series_approximation g M := fun r =>
  (number_field_norm_bound_under_residue_type x h g M _ (combined_bound_conditions_under_galois go l) r _ (Nat.le_add_right _ r) (Nat.le_add_left r _)).imp fun _ a => a.2
end good_triples_height.L
