import Proofs.polarization_ackermann_bound
import Proofs.dual_lattice_height_bounds

namespace bounded_height_framework.recursive_bound_theorems.dual_height_bound_instances
open bounded_height_framework.gaussian_theta_transformations bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds bounded_height_framework.gaussian_theta_transformations.Dual bounded_height_framework.gaussian_theta_transformations.height_discriminant_degree_bounds bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation bounded_height_framework.recursive_bound_theorems.effective_height_bound_results
open bounded_height_framework.recursive_bound_theorems.ackermann_iterate_bounds matrix_quadratic_forms
open scoped Nat

noncomputable def step_three (g n : ℕ) : ℕ :=
  8 * composed_bound_function_ackermann_iterate_bounds_3 composite_nat_function_def (8 * g) n * (explicit_exponent_sequence (8 * g) * explicit_exponent_sequence (8 * g))

theorem complexity_bound_positive (g n : ℕ) : 0 < step_three g n :=
  Nat.mul_pos (Nat.mul_pos (by omega) (bounded_by_ackermann_23 _ n).1) (Nat.mul_pos (base_bound_composition_holds _).1 (base_bound_composition_holds _).1)

theorem multiplicative_bound_property_dual_height_bound_instances : height_bound_with_correction (fun g => explicit_exponent_sequence g * explicit_exponent_sequence g) fun g M => upper_bound_function_ackermann_iterate_bounds_3 g M :=
  (main_theorem_smooth_frame_approximation_height_bounds (conjunction_of_eight_hypotheses_placeholder extract_state.gauss_norm extract_state.exact_transcendence_degree_integrality extract_state.form valuation_ring_smooth_frame_criterion_smooth_frame_approximation_height_bounds_3 main_result_instance_smooth_frame_approximation_height_bounds
    (theorem_chain_two_unconditional extract_state.gauss_norm valuation_ring_smooth_frame_criterion_smooth_frame_approximation_height_bounds_3) (theorem_chain_four_smooth_frame_approximation_height_bounds_3 extract_state.derivation_ratio_height_bound_holds (valuation_ring_smooth_frame_criterion_implies_derivation_smooth_frame valuation_ring_smooth_frame_criterion_smooth_frame_approximation_height_bounds_3)))
    integral_closure_namespace height_bound_base_change_result _ _ _ _ _ base_bound_composition_holds (fun g => (base_bound_composition_holds g).1) fun g M hM hd =>
      modular_inverse_implies_coprime_gaussian_theta_transformations_3 g M hM ((base_bound_composition_holds g).2 M hM hd).2.2.2.2.1).mono log_bound_inequality_ackermann_iterate_bounds_3

theorem iterated_bound_estimation {H : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds H) {M₁ N δ : ℕ → ℕ → ℕ} {L₁ L₂ L₃ C₁ : ℕ → ℕ}
    (hM : ∀ g n, M₁ g n ≤ H (g + n)) (hN : ∀ g M, N g M ≤ H (g + M)) (hδ : ∀ g M, δ g M ≤ H (g + M))
    (h₁ : ∀ g, L₁ g ≤ H g) (h₂ : ∀ g, L₂ g ≤ H g) (h₃ : ∀ g, L₃ g ≤ H g) (hC : ∀ t, C₁ t ≤ H t) (g n d : ℕ)
    {R : ℕ → ℕ → ℕ} (hR : R g n = 8 * M₁ (8 * g) n *
      (L₁ (8 * g) * L₂ (8 * g) * L₃ (8 * g) * (L₁ (8 * g) * L₂ (8 * g) * L₃ (8 * g)))) :
    dual_bound_expression R C₁ g n d + (N (8 * g) (R g n) * (δ (8 * g) (R g n))! ^ (6 * (8 * g)) +
      16 * (2 * (8 * g + 1)!) ^ (8 * g)) + 1 ≤ H^[200] (g + n + d) := by
  have two : ∀ {F : ℕ → ℕ → ℕ}, (∀ x y, F x y ≤ H (x + y)) → ∀ {k x y : ℕ}, x ≤ H^[k] (g + n + d) →
      y ≤ H^[k] (g + n + d) → F x y ≤ H^[k + 1 + 1] (g + n + d) := fun hF _ _ _ hx hy =>
    (hF _ _).trans (h.apply_G_le_next_iterate (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings hx hy))
  have hg : g ≤ H^[0] (g + n + d) := show g ≤ g + n + d by omega
  have hn : n ≤ H^[0] (g + n + d) := show n ≤ g + n + d by omega
  have hd : d ≤ H^[0] (g + n + d) := show d ≤ g + n + d by omega
  have hR' : R g n ≤ H^[30] (g + n + d) := by
    rw [hR]
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply two hM | apply pointwise_bound_implies_binary_bound h h₁
      | apply pointwise_bound_implies_binary_bound h h₂ | apply pointwise_bound_implies_binary_bound h h₃ | apply h.dual_scalar_mul_le
  have hS : g + R g n + d ≤ H^[32] (g + n + d) :=
    h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 31) (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 30) (h.up hg (by omega)) hR') (h.up hd (by omega))
  have hD : discriminant_bound_number_field.degree_bound_explicit (g + R g n + d) ≤ H^[100] (g + n + d) := by
    unfold discriminant_bound_number_field.degree_bound_explicit
    repeat' with_reducible first
      | exact h.up hS (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le
      | apply h.two_pow_q_le_C | apply h.factorial_le_iterate_succ_iterate_growth_coefficient
  unfold dual_bound_expression discriminant_bound_number_field.discriminant_error_bound
  generalize discriminant_bound_number_field.degree_bound_explicit (g + R g n + d) = D at hD
  generalize R g n = r at hR'
  clear hR hS
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply two hN | apply two hδ
    | apply pointwise_bound_implies_binary_bound h hC | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C | apply h.factorial_le_iterate_succ_iterate_growth_coefficient

theorem ackermann_bounded_sum_expression (g n d : ℕ) : dual_bound_expression step_three (fun t => ack 23 (t + 5)) g n d +
    upper_bound_function_ackermann_iterate_bounds_3 (8 * g) (step_three g n) + 1 ≤ ack 28 (g + n + d + 5) := by
  have hN := all_bounds_conjunction_established
  have up : ∀ {r x t : ℕ}, x ≤ ack r (t + 5) → r ≤ 25 → x ≤ (ack 26)^[5] t := fun hx hr =>
    (hx.trans (ack_mono_left _ hr)).trans (ackermann_bound_by_iterate_ackermann_iterate_bounds_3 (m := 25) (by omega) _)
  rw [Nat.add_comm _ 5]
  exact (ack_iterate_bound_step (m := 26) (by omega) (iterated_bound_estimation (C₁ := fun t => ack 23 (t + 5)) (ack_iterate_five_derivation_bound (by omega))
    (fun g n => up (iterate_bound_ack6_to_ack9 ackermann_bound_composite g n) (by omega))
    (fun g M => up ((busy_beaver_growth_bounds.2.2 5 le_rfl).2.2.2 g M) (by omega))
    (fun g M => up (two_variable_exponential_bound g M) (by omega))
    (fun g => up (hN.2.2.2.2.2 10 _ _ _ _ (by omega) bound_with_exponent_two_gaussian_theta_transformations_3 main_result_81
      (fun g => (hN.2.2.2.1 g).trans (ack_mono_left _ (by omega))) g) le_rfl) (fun g => up (hN.2.2.2.1 g) (by omega))
    (fun g => up (main_result_81 g) (by omega)) (fun t => up le_rfl (by omega)) g n d rfl) (by omega)).trans
      (iterate_ack_bound_algebraic_independence_bounding 27 5 _)

theorem intermediate_submodule_field_extension_valuation : existence_module_element_divisibility ∧ proportionality_of_height_satisfying_vectors ∧ height_equality_from_proportionality :=
  ⟨conclusion_gaussian_theta_transformations_2 periodic_divisibility_existence.2 periodic_divisibility_existence.1 main_existence_of_divisibility_threshold
      polynomial_span_from_ideal_vanishing, conclusion_gaussian_theta_transformations_5 periodic_divisibility_existence.2 main_existence_of_divisibility_threshold,
    height_equality_from_proportionality_main (conclusion_gaussian_theta_transformations_4 periodic_divisibility_existence.1 main_existence_of_divisibility_threshold
      polynomial_span_from_ideal_vanishing) multiplicativity_of_twisted_jacobian_determinant main_result_23 nondegenerate_implies_constant_property
      zero_monomial_not_in_ideal_gaussian_theta_transformations_2 constant_density_height_formula_property⟩

end bounded_height_framework.recursive_bound_theorems.dual_height_bound_instances
