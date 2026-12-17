module
public import Proofs.primitive_recursion_constructs
public import Proofs.diophantine_height_bounds_4
public import Proofs.valuation_height_bounds_4
public import Proofs.radical_coefficient_bounds

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

theorem computable_bound_from_rate {A : ℕ → ℕ → ℕ} (hA : ∀ d m : ℕ, extended_graph_type d (1 / ((m : ℝ) + 1)) (A d m)) :
    separable_polynomial_height_bound_field_height_bounds (compose_DCA_with_A_valuation_height_bounds_5 def_a_iterate_max_bound def_b_iterate_max_with_increment_bound A) :=
  compose_DCA_preserves_bound diophantine_approximation_bound_relates_def_a_def_b hA

theorem computable_from_computable_two {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => compose_DCA_with_A_valuation_height_bounds_5 def_a_iterate_max_bound def_b_iterate_max_with_increment_bound A p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  compose_DCA_computable primrec_opaque_triple_fn_a.to_comp primrec_opaque_triple_fn_b.to_comp hA

theorem computable_bound_from_rate_variant {C' : ℕ → ℕ → ℕ} (hC : ∀ d m : ℕ, height_bound_property_diophantine_approximation_height_bounds d (1 / ((m : ℝ) + 1)) (C' d m)) :
    additive_height_bound (compose_DC_with_Cprime def_a_iterate_max_bound def_b_iterate_max_with_increment_bound C') :=
  compose_DC_Cprime_preserves_bound diophantine_approximation_bound_relates_def_a_def_b hC

theorem computable_variant_from_computable_two {C' : ℕ → ℕ → ℕ} (hC : Computable₂ C') :
    Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      compose_DC_with_Cprime def_a_iterate_max_bound def_b_iterate_max_with_increment_bound C' p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  compose_DC_Cprime_computable primrec_opaque_triple_fn_a.to_comp primrec_opaque_triple_fn_b.to_comp hC

theorem number_field_result (F : Type) [Field F] [NumberField F] {K : ℕ → ℕ} (hK : height_inequality_bound_valuation_height_bounds_5_2 F K) :
    diophantine_approximation_simple F (compose_DC_with_K def_a_iterate_max_bound def_b_iterate_max_with_increment_bound K) :=
  compose_DCK_preserves_bound F diophantine_approximation_bound_relates_def_a_def_b hK

theorem computable_number_field_construction {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ × ℕ => compose_DC_with_K def_a_iterate_max_bound def_b_iterate_max_with_increment_bound K p.1 p.2.1 p.2.2 :=
  compose_DCK_computable primrec_opaque_triple_fn_a.to_comp primrec_opaque_triple_fn_b.to_comp hK

theorem transform_preserves_resultant_height_bound {K : ℕ → ℕ} (hK : ∀ m : ℕ, abc_inequality (1 / ((m : ℝ) + 1)) (K m)) :
    polynomial_root_bound_property (bound_function_valuation_height_bounds_5 def_a_iterate_max_bound def_b_iterate_max_with_increment_bound K) :=
  main_bound_theorem_valuation_height_bounds_5 diophantine_approximation_bound_relates_def_a_def_b hK

theorem triple_computability {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ × ℕ => bound_function_valuation_height_bounds_5 def_a_iterate_max_bound def_b_iterate_max_with_increment_bound K p.1 p.2.1 p.2.2 :=
  bound_function_computable_valuation_height_bounds_5_2 primrec_opaque_triple_fn_a.to_comp primrec_opaque_triple_fn_b.to_comp hK

theorem shifted_function_satisfies_property {K : ℕ → ℕ} (hK : ∀ m : ℕ, abc_inequality (1 / ((m : ℝ) + 1)) (K m)) :
    resultant_height_bound_variant (fun e H n => bound_function_valuation_height_bounds_5 def_a_iterate_max_bound def_b_iterate_max_with_increment_bound K e H n + 1) :=
  shift_preserves_property (transform_preserves_resultant_height_bound hK)

theorem constructed_function_satisfies {K : ℕ → ℕ} (hK : ∀ m : ℕ, abc_inequality (1 / ((m : ℝ) + 1)) (K m)) :
    eval_height_bound_valuation_height_bounds_5_3 (bound_function_valuation_height_bounds_5 def_a_iterate_max_bound def_b_iterate_max_with_increment_bound K) :=
  property_implies_3 (transform_preserves_resultant_height_bound hK)

end valuation_height_bounds_4
