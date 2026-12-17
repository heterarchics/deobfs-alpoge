module
public import Proofs.fast_growing_iterate_bounds
public import Proofs.elliptic_point_height_bound
public import Proofs.integral_bound_estimates
public import Proofs.integral_point_height
public import Proofs.cubic_curve_integral_points
public import Proofs.lift_growth_resultant
public import Proofs.lift_minimal_polynomial
public import Proofs.coprime_representations
public import Proofs.integral_point_heights_2
public import Proofs.monotone_integral_height_bounds
public import Proofs.integral_points_bound
public import Proofs.elliptic_valuation_bounds
public import Proofs.integral_height_invariance
public import Proofs.field_extension_transcendence
public import Proofs.integral_valuation_kahler

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.Integral
open NumberField Height Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_3.matrix_filtration_data valuation_height_bounds_3.heights_valuations_kahler

theorem integral_growth_transfer (facts : discriminant_log_height_bounds) (smooth : basis_with_valuation_existence) (triple_from_pair : basis_properties_conjecture)
    (trace : kaehler_trace_equivalence_heights_valuations_kahler) (G G' : ℕ → ℕ) (hG : good_function_structure_probabilistic_independence_bounds G) (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) :
    (unconditional_height_bound_implicit_height_bound_framework G → integral_points_count_bound (G' 0) ∧ scaling_height_bound_integral_point_heights_2 G' ∧ binary_form_representations_bound G') ∧
      (degree_constrained_height_bound G → integral_points_field_count_bound G') ∧ (zero_set_cardinality_bound_heights_valuations_kahler G → form_solutions_number_field_bound G') := by
  obtain ⟨-, -, -, tower_growth_result, -, -, -, hlift, -, -, -⟩ := growth_hierarchy_axioms_holds G hG
  have hGG' : ∀ i ≤ 3, ∀ b, G^[99 ^ i] b ≤ G' b := fun i hi b =>
    (tower_growth_result _ _ b b (Nat.pow_le_pow_right (by norm_num) hi) le_rfl).trans (hG' b)
  have lift : ∀ i, i + 1 ≤ 3 → Lift G^[99 ^ i] G' := fun i hi =>
    ⟨(hlift i (i + 1) (by omega)).1, fun b => ((hlift i (i + 1) (by omega)).2 b).trans (hGG' (i + 1) hi b)⟩
  have lift₀ : Lift G G' := by have h := lift 0 (by norm_num); rwa [pow_zero, Function.iterate_one] at h
  have lift_single_arg : Lift G^[99] G' := by have h := lift 1 (by norm_num); rwa [pow_one] at h
  have lift_iterated : Lift G^[99] G^[99 ^ 2] := by have h := hlift 1 2 (by norm_num); rwa [pow_one] at h
  have le₁ : ∀ b, G b ≤ G^[99] b := fun b => by
    have h := tower_growth_result 1 99 b b (by norm_num) le_rfl; rwa [Function.iterate_one] at h
  have h_disc_bound : discriminant_and_height_bound G^[99] := facts G G^[99] ⟨hG, fun b => le_rfl⟩
  have sum := opaque_theorem_11 valuation_bounds_on_elliptic_points_result height_properties_and_invariance_integral point_height_inequality_main_result
  refine ⟨fun hF => ?_, fun hS => integral_points_transfer_lifting height_properties_and_invariance_integral point_height_inequality_main_result sum G^[99] G' lift_single_arg h_disc_bound
    (monotone_property_h hS le₁), fun hP => lift_preserves_property_main_integral_point_heights existence_of_derivation_extension_main (main_implication_chain_1_integral_point_heights_2 smooth triple_from_pair trace) G G'
    lift₀ hP⟩
  have weak := integral_points_transfer_lifting_general height_properties_and_invariance_integral point_height_inequality_main_result sum G^[99] G' lift_single_arg h_disc_bound (monotone_property_g hF le₁)
  exact ⟨weak.1, weak.2, main_integral_theorem _ G' (lift 2 (by norm_num)) (lift_preserves_minimal_polynomial_property_integral_point_heights_3 G^[99] _ lift_iterated
    (lift_resultant_bound_transfer_integral_point_heights_3 G G^[99] ⟨hG, fun b => le_rfl⟩) (monotone_property_g hF le₁))⟩

private theorem lift_and_bound_iteration {G G' : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) :
    Lift G^[99] G' ∧ ∀ b, G b ≤ G^[99] b := by
  obtain ⟨-, -, -, tower_growth_result, -, -, -, hlift, -, -, -⟩ := growth_hierarchy_axioms_holds G hG
  have h := hlift 1 2 (by norm_num)
  rw [pow_one] at h
  refine ⟨⟨h.1, fun b => (h.2 b).trans ((tower_growth_result _ _ b b (by norm_num) le_rfl).trans (hG' b))⟩, fun b => ?_⟩
  have h' := tower_growth_result 1 99 b b (by norm_num) le_rfl
  rwa [Function.iterate_one] at h'

theorem integral_growth_conclusion (facts : discriminant_log_height_bounds) (G G' : ℕ → ℕ) (hG : good_function_structure_probabilistic_independence_bounds G)
    (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) (hF : unconditional_height_bound_implicit_height_bound_framework G) : integral_points_bound_def G' :=
  integral_points_bound_theorem height_properties_and_invariance_integral point_height_inequality_main_result
    (opaque_theorem_11 valuation_bounds_on_elliptic_points_result height_properties_and_invariance_integral point_height_inequality_main_result) G^[99] G' (lift_and_bound_iteration hG hG').1
    (facts G G^[99] ⟨hG, fun b => le_rfl⟩) (monotone_property_g hF (lift_and_bound_iteration hG hG').2)

theorem integral_main_existence (facts : discriminant_log_height_bounds) (smooth : basis_with_valuation_existence) (triple_from_pair : basis_properties_conjecture)
    (trace : kaehler_trace_equivalence_heights_valuations_kahler) : lift_implies_all_bounds := by
  intro G G' left_kernel_of_one_minus_eps
  obtain ⟨-, -, -, -, -, -, -, -, hle, -, -⟩ := growth_hierarchy_axioms_holds G left_kernel_of_one_minus_eps.1
  exact integral_growth_transfer facts smooth triple_from_pair trace G G' left_kernel_of_one_minus_eps.1 fun b =>
    (hle 3 (by norm_num) b).trans (by have h := left_kernel_of_one_minus_eps.2 b; rwa [Function.iterate_one] at h)

theorem integral_computable_witness (facts : discriminant_log_height_bounds) (smooth : basis_with_valuation_existence) (triple_from_pair : basis_properties_conjecture)
    (trace : kaehler_trace_equivalence_heights_valuations_kahler) (G : ℕ → ℕ) (hG : good_function_structure_probabilistic_independence_bounds G) (hc : Computable G) :
    ∃ G' : ℕ → ℕ, Computable G' ∧
      (unconditional_height_bound_implicit_height_bound_framework G → integral_points_count_bound (G' 0) ∧ scaling_height_bound_integral_point_heights_2 G' ∧ binary_form_representations_bound G' ∧ integral_points_bound_def G') ∧
        (degree_constrained_height_bound G → integral_points_field_count_bound G') ∧ (zero_set_cardinality_bound_heights_valuations_kahler G → form_solutions_number_field_bound G') := by
  obtain ⟨h₁, h₂, h₃⟩ := integral_growth_transfer facts smooth triple_from_pair trace G G^[99 ^ 3] hG fun b => le_rfl
  refine ⟨G^[99 ^ 3], ?_, fun hF => ⟨(h₁ hF).1, (h₁ hF).2.1, (h₁ hF).2.2,
    integral_growth_conclusion facts G _ hG (fun _ => le_rfl) hF⟩, h₂, h₃⟩
  induction 99 ^ 3 with
  | zero => exact Computable.id
  | succ n ih => exact (hc.comp ih).of_eq fun b => (Function.iterate_succ_apply' G n b).symm

end valuation_height_bounds_3.Integral
