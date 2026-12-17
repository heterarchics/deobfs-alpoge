import Proofs.valuation_subring_properties
import Proofs.scheme_height_bounds_2

namespace bounded_height_framework.algebraic_independence_bounding
open scheme_height_bounds boundary_divisor_structure

theorem sum_map_inl_x : valuation_frame_bundle :=
  ⟨extended_scheme_structure_instance, (reduced_basis_valuation.diophantine_approximation_bounds.done reduced_basis_valuation.fin_curry_equiv).2.2.1, tensor_product_is_integral_domain_scheme_height_bounds.f_is_additive extended_scheme_structure_instance, main_approximation_theorem.main_hypotheses_bundle, from_scheme_height_bounds_2, from_scheme_height_bounds_3⟩

theorem valuation_subring_axioms.computable_triple_conjunction (h : valuation_subring_axioms) (t : hypotheses) (k : Scheme.scheme_data_bundle) (w : smooth_proper_integral_curve.base_change_compatibility_condition)
    (s : full_equivalence_data.formally_smooth_derivation_equiv) (f : finiteness_and_characterization_property) (v : valuation_algebraic_dependence_2.algebraic_dependence_criterion_valuation_algebraic_dependence_2) (p : bounded_degree_bivariate_factorization) (G : ℕ → ℕ) (c : Computable G) (r : schmidt_bass_condition G) :
    reduction_axioms ∧ computable_linear_bound_exists ∧ computable_prime_sum_bound_exists :=
  have d := h.local_form_existence sum_map_inl_x (h.inject_extended_element t sum_map_inl_x (definable_field_height_frame.valuation_implication_chain.done extended_scheme_structure_instance.combined_axioms extended_scheme_structure_instance.def_X extended_scheme_structure_instance.alg_val_extension))
    (Loc.iterate_satisfies_property extended_scheme_structure_instance (main_theorems_and_valuation_conditions.done extended_scheme_structure_instance) sum_map_inl_x.val) (implies_scheme_height_bounds_5 v)
  h.valuation_subring_triple_property (opaque_instance_construction k w) from_scheme_height_bounds_3 s f p (h.computable_function_implication G c r) d.1 d.2

end bounded_height_framework.algebraic_independence_bounding
