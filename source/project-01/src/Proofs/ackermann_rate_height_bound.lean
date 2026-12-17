import Proofs.valuation_independence_axioms
import Proofs.valuation_extension_complex
import Proofs.eight_fold_decomposition_transfer
import Proofs.gaussian_theta_height_bound
import Proofs.ring_integer_conjecture

namespace bounded_height_framework_2.recursive_bound_theorems.ackermann_rate_bounds
open bounded_height_framework_2.gaussian_theta_transformations bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.recursive_bound_theorems.approximation_condition_weighted_triple_approximation bounded_height_framework_2.recursive_bound_theorems.effective_height_bound_results bounded_height_framework_2.recursive_bound_theorems.ackermann_iterate_bounds
open matrix_quadratic_forms_2 matrix_quadratic_forms_2.field_jacobian_criterion_main NumberField Module
open scoped Nat

open valuation_independence_properties in
theorem extract_state : field_jacobian_criterion_main.verification_structure_A := ⟨isometry_embedding_implies_correlation_vanishing, separable_independence_preservation_property, independence_axiom_property, valuation_existence_instance, embedding_structure_valuation_independence_properties, valuation_power_decomposition,
  congruence_implies_bound, galois_point_extension, nonzero_coefficient_instance, ideal_height_to_bound_instance, valuation_ring_smooth_frame_criterion_smooth_frame_approximation_height_bounds_3, polarization_data_result, _, _, dual_height_bound_instances.ackermann_dual_height_bound⟩

private theorem log_discriminant_nonneg_ackermann_rate_bounds (K : Type) [Field K] [NumberField K] : 0 ≤ Real.log |(discr K : ℝ)| := by
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg _

theorem factorial_divisibility_bound (G M : ℕ) (M₀ : M ≠ 0) (hM : (ack 9 (G + 5))! ∣ M) : height_bound_property_matrix_quadratic_forms_2 G M fun d => ack 23 (G + M + d + 5) := by
  intro L _ _ z
  obtain ⟨y, hy, e⟩ := z.exists_same_logheight_preimage M₀
  have h := (factorial_ackermann_bound G 0).2 M (Nat.pos_of_ne_zero M₀) hM z.Ω z.symm_implies L z.i y hy
  have le : ((G + 2 : ℕ) : ℝ) ≤ ack 23 (G + M + finrank ℚ L + 5) :=
    Nat.cast_le.2 (le_trans (by omega) (lt_ack_right _ _).le)
  have D₀ := log_discriminant_nonneg_ackermann_rate_bounds L
  simp only [add_zero, Nat.cast_zero, zero_add, div_one, e] at h
  push_cast at le
  nlinarith [mul_le_mul_of_nonneg_right le D₀, Height.logHeight_nonneg z.y, mul_nonneg G.cast_nonneg D₀]

private theorem iterated_bound_estimation {H M₀ C : ℕ → ℕ} (h : good_basis_data H) (hM : ∀ t, M₀ t ≤ H t) (hC : ∀ t, C t ≤ H t) (g d : ℕ) :
    g * ((composite_degree_bound_eight_fold_decomposition_main (fun G => (M₀ G)!) C g d + 7) * composite_degree_bound_eight_fold_decomposition_main (fun G => (M₀ G)!) C g d) ≤ H^[200] (g + d) := by
  have hg : g ≤ H^[0] (g + d) := show g ≤ g + d by omega
  have hd : d ≤ H^[0] (g + d) := show d ≤ g + d by omega
  have hδ : tower_exponent_bound_matrix_quadratic_forms (8 * g) 4 ≤ H^[20] (g + d) := by
    unfold tower_exponent_bound_matrix_quadratic_forms
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono
      | apply h.two_pow_q_le_C
  have hc : composite_degree_bound_eight_fold_decomposition_main (fun G => (M₀ G)!) C g d ≤ H^[190] (g + d) := by
    have hL : modified_multiplicity (fun G => (M₀ G)!) (8 * g) ≤ H^[40] (g + d) := by
      unfold modified_multiplicity
      repeat' with_reducible first
        | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply pointwise_bound_implies_binary_bound h hM
        | apply h.valuation_mul_mono | apply h.factorial_le_iterate_succ_iterate_growth_coefficient
    unfold composite_degree_bound_eight_fold_decomposition_main
    generalize modified_multiplicity _ _ = M at hL
    have hD : d * factorial_bound_gkn (8 * g) 1 M ≤ H^[80] (g + d) := by
      unfold factorial_bound_gkn
      repeat' with_reducible first
        | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.valuation_mul_mono | apply h.two_pow_q_le_C
        | apply h.factorial_le_iterate_succ_iterate_growth_coefficient
    unfold degree_bound_formula_eight_fold_decomposition_main discriminant_bound_number_field.discriminant_error_bound
    generalize d * factorial_bound_gkn (8 * g) 1 M = D at hD
    generalize tower_exponent_bound_matrix_quadratic_forms (8 * g) 4 = δ at hδ
    dsimp only
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply pointwise_bound_implies_binary_bound h hC
      | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono | apply h.two_pow_q_le_C | apply h.factorial_le_iterate_succ_iterate_growth_coefficient
  generalize composite_degree_bound_eight_fold_decomposition_main _ C g d = c at hc
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.valuation_mul_mono

theorem height_bound_monotone_ackermann_rate_bounds {K : Type} [Field K] [NumberField K] {A : gaussian_theta_transformations.proper_integral_group_scheme K} {m H H'}
    (h : derivation_restrictions_and_valuation K A m H) (le : H ≤ H') : derivation_restrictions_and_valuation K A m H' :=
  ⟨h.1.imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans le⟩, fun 𝒩 n => (h.2 𝒩 n).imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans le⟩⟩

theorem cover_implies_ackermann_rate_bound (of_target : polynomial_growth_condition_valuation_extension_main_theorems) (cover : triviality_implies_triviality) : height_bound_with_error_valuation_extension_main_theorems fun g d => ack 26 (g + d + 5) := by
  intro K _ A S good m hm H E_element_sum_zero
  refine height_bound_monotone_ackermann_rate_bounds (of_target _ (cover extract_state.embedding_structure_valuation_independence_properties _ (fun t => ack 23 (t + 5))
    (fun _ _ k => ack_mono_right 23 (Nat.add_le_add_right k 5)) (fun _ => Nat.factorial_ne_zero _) factorial_divisibility_bound)
      K A S good m hm H E_element_sum_zero) (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) ?_))
  · exact ((ack_iterate_bound_step (m := 24) (by omega) (iterated_bound_estimation (M₀ := fun G => ack 9 (G + 5)) (ack_iterate_five_derivation_bound (by omega))
      (fun t => (ack_mono_left _ (by omega)).trans (fixed_point_norm_bound (m := 23) (by omega) t))
      (fixed_point_norm_bound (m := 23) (by omega)) _ _) (by omega)).trans (iterate_ack_bound_algebraic_independence_bounding 25 5 _)).trans_eq
        (congrArg _ (add_comm _ _))
  · exact add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _))
      (log_discriminant_nonneg_ackermann_rate_bounds K)

theorem ackermann_bound_amplification (of_target : height_bound_with_error_valuation_extension_main_theorems fun g d => ack 26 (g + d + 5)) :
    uniform_height_bound_def fun g d => 3 * ack 28 (g + d + 5) := by
  intro K _ A S good m hm
  refine height_bound_monotone_ackermann_rate_bounds (of_target K A S good m hm _ (dual_height_bound_instances.ackermann_bound_theorem_instance 0 K A S good m hm)) ?_
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (log_discriminant_nonneg_ackermann_rate_bounds K)
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have le := div_le_self s₀ d₁
  have low := div_nonneg s₀ (zero_le_one.trans d₁)
  have c₁ : ((A.dim + 2 : ℕ) : ℝ) ≤ ack 28 (A.dim + finrank ℚ K + 5) :=
    Nat.cast_le.2 (le_trans (by omega) (lt_ack_right _ _).le)
  have c₂ : (ack 26 (A.dim + finrank ℚ K + 5) : ℝ) ≤ ack 28 (A.dim + finrank ℚ K + 5) :=
    Nat.cast_le.2 (ack_mono_left _ (by omega))
  simp only [add_zero, Nat.cast_zero, zero_add, div_one, add_assoc (1 : ℝ)]
  push_cast at c₁ ⊢
  generalize (_ + Real.log _) / (finrank ℚ K : ℝ) = t at le low
  generalize _ + Real.log _ = s at s₀ le
  nlinarith [mul_le_mul c₁ le low (by positivity), mul_le_mul_of_nonneg_right c₂ s₀, Nat.cast_nonneg (α := ℝ) A.dim,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) A.dim) low]

end bounded_height_framework_2.recursive_bound_theorems.ackermann_rate_bounds

namespace abelian_variety_computability
open NumberField Module proper_integral_group_scheme bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main bounded_height_framework_2.recursive_bound_theorems.ackermann_rate_bounds

def dense_height_bound_property (c : ℕ → ℕ → ℕ) : Prop := universal_quantifier_over_fields c fun {K _ A} P q C => A.topological_krull_dim_nat_ramification_uniformization ≠ 0 → IsDense (rational_submodule_of_morphism P) →
  1 ≤ C * q ∧ ∀ m, m.analytic_extension_into_cone → derivation_restrictions_and_valuation K A.integral_structure_to m (C * (1 + Real.log |(discr K : ℝ)|) * q)

theorem product_of_good_functions_satisfies_target {c C : ℕ → ℕ → ℕ} (option_condition : dense_orbit_prime_bound c) (h : uniform_height_bound_def C) :
    dense_height_bound_property fun g d => (C g d + 1) * c g d := by
  intro K _ A m X P q hq g₀ dense
  obtain ⟨S, good, sum⟩ := option_condition K A m X P q hq g₀ dense
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have C₀ := Nat.cast_nonneg (α := ℝ) (C A.topological_krull_dim_nat_ramification_uniformization (finrank ℚ K))
  refine ⟨?_, fun f hf => height_bound_monotone_ackermann_rate_bounds (h K A.integral_structure_to S (fun w hw => (good w hw).integral_structure_to) f hf) ?_⟩
  · push_cast
    nlinarith
  · change (C A.topological_krull_dim_nat_ramification_uniformization _ : ℝ) * _ ≤ _
    push_cast
    generalize ∑ w ∈ S, Real.log _ = s at s₀ sum
    generalize Real.log _ = D at D₀
    have key : 1 + s + D ≤ (1 + D) * (c A.topological_krull_dim_nat_ramification_uniformization (finrank ℚ K) * q) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left key C₀]

end abelian_variety_computability
