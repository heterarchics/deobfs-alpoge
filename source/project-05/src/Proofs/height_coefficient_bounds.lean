module
public import Proofs.cardinality_degree_bound
public import Proofs.algebraic_height_bounds_5
public import Proofs.bounded_growth_height_estimates
public import Proofs.perm_truncated_matrix_det
public import Proofs.minpoly_algebraic_extension
public import Proofs.block_polynomial_bounds
public import Proofs.partial_sum_height_bounds_2
public import Proofs.partial_sum_height_bounds
public import Proofs.polynomial_l1_norm_height
public import Proofs.bounded_growth_embeddings
public import Proofs.algebra_map_injectivity
public import Proofs.monic_root_lift
public import Proofs.dft_coefficient_extraction
public import Proofs.algebraic_height_bounds_2
public import Proofs.number_field_derivations
public import Proofs.derivation_chain_rule
public import Proofs.mv_poly_height_preservation
public import Proofs.splitting_field_galois_bound
public import Proofs.derivation_chain_prop
public import Proofs.splitting_field_bound
public import Proofs.subring_closure_property
public import Proofs.derivation_determinant_height_bounds
public import Proofs.spanning_submatrix_invertibility
public import Proofs.height_monotonicity
public import Proofs.galois_invariance_height
public import Proofs.diophantine_approximation_dichotomy

@[expose] public section

namespace bounded_height_framework.height_bound_implications.bounded_model_framework
open bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

def imaginary_form_dominates (G₀ : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G : ℕ → ℕ, (∀ b, G₀ b ≤ G b) → P G

def base_sequence_definition : ℕ → ℕ := composed_threshold bounded_growth_and_height_estimates.integral_bound_combined four_times_factorial_cubed

def total_cost_function (field exchange coords : ℕ → ℕ) (b : ℕ) : ℕ :=
  field b + exchange b + growth_bound_composition_algebraic_height_bounds_5 coords b + base_sequence_definition b + partial_sums_and_smoothness_properties.nested_function_composition bounded_growth_and_height_estimates.integral_bound_combined base_sequence_definition b

def cumulative_sum_with_penalty (linear_independent_specialization_trivial height data extra : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (linear_independent_specialization_trivial i + b_times_b_plus_six_plus_one i + height i + data i + extra i + 100 * (i + 1) ^ 5)

theorem height_coefficient_bound_main : height_coefficient_bound_algebraic_height_bounds_5 := surjectivity_implies_height_bound algebraic_closure_surjectivity_holds

theorem number_field_height_bounds_main : number_field_height_bounds_algebraic_height_bounds_5 := alias_of integral_element_height_axioms_hold height_coefficient_bound_main

theorem base_sequence_height_preservation : height_bound_arithmetic bounded_growth_and_height_estimates.integral_bound_combined := by
  intro X b s K _ 𝒟 hX hs hK
  refine ⟨fun f hf => ⟨bounded_growth_and_height_estimates.isHeighty_inv hX hf, fun i => ?_⟩, fun v boolean_component_weight => ?_, fun ι _ v P hι boolean_component_weight hP => ?_⟩
  · exact bounding_functions_and_cardinality.relation_monotone_in_b integral_element_height_axioms_hold hX
      (bounded_growth_and_height_estimates.deriv_integral_explicit integral_element_height_axioms_hold multivariate_polynomial_height_axioms_hold number_field_height_bounds_main derivation_chain_rule_algebraic_height_bounds_5_3 hX 𝒟 i hs hK hf)
      (by unfold bounded_growth_and_height_estimates.integral_bound_combined; omega)
  · exact bounding_functions_and_cardinality.relation_monotone_in_b integral_element_height_axioms_hold hX
      (bounded_growth_and_height_estimates.det_integral_bound integral_element_height_axioms_hold multivariate_polynomial_height_axioms_hold number_field_height_bounds_main derivation_chain_rule_algebraic_height_bounds_5_3 hX 𝒟 hs hK v boolean_component_weight)
      (by unfold bounded_growth_and_height_estimates.integral_bound_combined; omega)
  · exact bounding_functions_and_cardinality.relation_monotone_in_b integral_element_height_axioms_hold hX (bounded_growth_and_height_estimates.aeval_integral_bound integral_element_height_axioms_hold hX v P hι boolean_component_weight hP)
      (by unfold bounded_growth_and_height_estimates.integral_bound_combined; omega)

theorem opaque_constant_conjugate_expression_property : polynomial_conjugate_expression_property four_times_factorial_cubed := fun d b =>
  ⟨block_polynomial b, block_polynomial b ^ d.factorial, block_polynomial_2_adic_bound b, block_polynomial_power_2_adic_bound b, fun K _ ζ x =>
    ⟨block_polynomial_eval_correctness ζ x b, by rw [map_pow, block_polynomial_eval_correctness]; rfl⟩⟩

theorem base_sequence_perturbation_bound : imaginary_form_dominates base_sequence_definition height_bound_property_algebraic_height_bounds_5_3 := by
  intro G hG X b₀ b s d t c 𝔽 hX hb₀ hs hd a
  have mono : Monotone four_times_factorial_cubed := fun _ _ h =>
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.factorial_le h) 3)
  obtain ⟨h₁, h₂⟩ := combined_bound_via_sequences integral_element_height_axioms_hold number_field_derivation_existence_instance base_sequence_height_preservation opaque_constant_conjugate_expression_property mono
    𝔽 hX hb₀ hs hd a
  exact ⟨bounding_functions_and_cardinality.relation_monotone_in_b integral_element_height_axioms_hold hX (pred_preserved_under_map hX h₂) (hG b),
    bounding_functions_and_cardinality.relation_monotone_in_b integral_element_height_axioms_hold hX (pred_preserved_under_map hX h₁) (hG b)⟩

theorem composed_case_perturbation_bound : imaginary_form_dominates (partial_sums_and_smoothness_properties.nested_function_composition bounded_growth_and_height_estimates.integral_bound_combined base_sequence_definition) nonvanishing_height_property := by
  intro G hG X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  obtain ⟨h₀, h₁⟩ := partial_sums_and_smoothness_properties.frame_value_nonzero_and_smooth multivariate_polynomial_height_axioms_hold integral_element_height_axioms_hold base_sequence_height_preservation
    (base_sequence_perturbation_bound _ fun _ => le_rfl) X b₀ b₁ b s d t c 𝔽 𝒟 S 𝒯 hX hb₀ hb₁ hs hd hc φ
  exact ⟨h₀, bounding_functions_and_cardinality.relation_monotone_in_b integral_element_height_axioms_hold hX h₁ (hG b)⟩

theorem field_exchange_coords_composed_perturbation_bound {field exchange coords : ℕ → ℕ} (hF : imaginary_form_dominates field number_field_generator_property)
    (hE : imaginary_form_dominates exchange implicit_function_height_bound) (hC : separable_discriminant_bound coords) :
    imaginary_form_dominates (tower_growth_bound_algebraic_height_bounds_5 (total_cost_function field exchange coords)) galois_descent_property_algebraic_height_bounds_5 := fun _ hG =>
  height_one_spectrum_main_theorem integral_element_height_axioms_hold multivariate_polynomial_height_axioms_hold (hF _ fun b => by unfold total_cost_function; omega) number_field_derivation_existence_instance
    (growth_condition_implies_property_algebraic_height_bounds_5 _ derivation_chain_rule_algebraic_height_bounds_5_3 (hE _ fun b => by unfold total_cost_function; omega))
    (growth_bound_dominates_algebraic_height_bounds_5 integral_element_height_axioms_hold root_existence_lift_proposition height_coefficient_bound_main number_field_height_bounds_main hC fun b => by unfold total_cost_function; omega)
    (base_sequence_perturbation_bound _ fun b => by unfold total_cost_function; omega)
    (composed_case_perturbation_bound _ fun b => by unfold total_cost_function; omega) main_result_14 (splitting_field_bound_implies_galois_construction splitting_field_bound_main_result)
    (prop_five_term_chain_holds derivation_chain_rule_algebraic_height_bounds_5_3 subring_pair_closure_property_algebraic_height_bounds_5_3 derivation_determinant_formula_algebraic_height_bounds_5_3 matrix_invertibility_from_spanning_algebraic_height_bounds_5_3) hG

theorem second_base_case_perturbation_bound : imaginary_form_dominates b_times_b_plus_six_plus_one height_bound_property_algebraic_height_bounds_5_2 := by
  intro G hG X b d F _ _ x₀ hd hX hb S
  refine (height_log_bound_from_set X b d F x₀ hd hX hb S).trans_le ?_
  have nonvanishing_log_representation : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG b) nonvanishing_log_representation

theorem diophantine_approximation_bound_bounded_model_framework {sum_lo_sq_times linear_independent_specialization_trivial height data : ℕ → ℕ} {geometric_bound_sequence : ℕ → ℕ → ℕ} (hV : minimal_structure_bound_holds sum_lo_sq_times geometric_bound_sequence)
    (hD : imaginary_form_dominates linear_independent_specialization_trivial step_down_property) (hH : imaginary_form_dominates height log_height_bound_property_algebraic_height_bounds_5) (hA : imaginary_form_dominates data galois_descent_property_algebraic_height_bounds_5) (hP : finite_place_bounds)
    (d n : ℕ) :
    diophantine_approximation_height_bounds.height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (iterated_triple_composition_b (cumulative_sum_with_penalty linear_independent_specialization_trivial height data fun b => sum_lo_sq_times (cardinality_upper_bound_formula b))
      (fun b m => 2 * scaled_bound_bounded_model_framework_2 cardinality_upper_bound_formula geometric_bound_sequence b m) d n) := by
  have hle : ∀ b, linear_independent_specialization_trivial b + b_times_b_plus_six_plus_one b + height b + data b + sum_lo_sq_times (cardinality_upper_bound_formula b) + 100 * (b + 1) ^ 5 ≤
      cumulative_sum_with_penalty linear_independent_specialization_trivial height data (fun b => sum_lo_sq_times (cardinality_upper_bound_formula b)) b := fun b =>
    Finset.single_le_sum (f := fun i => linear_independent_specialization_trivial i + b_times_b_plus_six_plus_one i + height i + data i + sum_lo_sq_times (cardinality_upper_bound_formula i) +
      100 * (i + 1) ^ 5) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ b)
  have hmono : Monotone (cumulative_sum_with_penalty linear_independent_specialization_trivial height data fun b => sum_lo_sq_times (cardinality_upper_bound_formula b)) := fun _ _ h =>
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))
  have hsum : ∀ b, linear_independent_specialization_trivial b + b_times_b_plus_six_plus_one b + height b + data b + sum_lo_sq_times (cardinality_upper_bound_formula b) ≤
      cumulative_sum_with_penalty linear_independent_specialization_trivial height data (fun b => sum_lo_sq_times (cardinality_upper_bound_formula b)) b := fun b => (Nat.le_add_right _ _).trans (hle b)
  exact main_growth_bound_theorem_bounded_model_framework_2 hV main_result_40 main_theorem_diophantine_approximation_bound hmono (fun b => (Nat.le_add_left _ _).trans (hle b))
    (fun b => (Nat.le_add_left _ _).trans (hsum b)) (hD _ fun b => le_trans (by omega) (hsum b))
    (second_base_case_perturbation_bound _ fun b => le_trans (by omega) (hsum b)) (hH _ fun b => le_trans (by omega) (hsum b))
    (hA _ fun b => le_trans (by omega) (hsum b)) hP galois_invariance_of_value_main monotonicity_property_holds d n

end bounded_height_framework.height_bound_implications.bounded_model_framework
