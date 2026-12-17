module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.weight_predicate_preservation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

def prop_exists_large_sieve : Prop :=
  ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {integral_fixed_point_structure Q q₁ : ℕ} [NeZero integral_fixed_point_structure] [NeZero Q] [NeZero q₁],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q ≤ integral_fixed_point_structure → h_real_value ≤ Real.log integral_fixed_point_structure →
    Real.log integral_fixed_point_structure + Real.log h + 40 * Real.log sc.T ≤ US → Real.log q₁ ≤ z →
    ∃ Q₂ q_one_2 Q₃ : ℕ, ∃ _ : NeZero Q₂, ∃ _ : NeZero q_one_2, ∃ _ : NeZero Q₃,
      h * sc.T ^ 2 * Q ≤ Q₂ ∧ 4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q₂ ≤ q_one_2 ∧ (q₁ : ℝ) * sc.T ^ 10 ≤ q_one_2 ∧
      (q_one_2 : ℝ) * sc.T ^ 10 ≤ Q₃ ∧ h_real_value ≤ Real.log q_one_2 ∧ Real.log q_one_2 + 10 * Real.log sc.T ≤ US ∧
      Real.log Q₃ ≤ US ∧ Nonempty (∀ x : integral_section_main Φ β r, w.field_sieve_data sc q_one_2 ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)) ∧
      Nonempty (∀ x : integral_section_main Φ β r, w.field_sieve_data sc Q₃ ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η))

theorem large_sieve_exists : prop_exists_large_sieve := by
  refine ⟨2000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc integral_fixed_point_structure Q q₁ _ _ _ hN hR bounded_section_degree hl₁ hl₂ h_witness_13
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one analytic_approx
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_locally_noetherian : Real.log 2 ≤ Real.log sc.T :=
    Real.log_le_log (by norm_num)
      (le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT)
  clear hT
  have h_log2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_bound_chain : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ analytic_approx (by norm_num : 2 ≤ 2000)) hR.env.t_upper_bound
  have h_one_le_t_sq : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ analytic_approx
  have norm_le_one_2 : 1 ≤ h := le_trans h_one_le_t_sq h_bound_chain
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := lt_of_lt_of_le zero_lt_one norm_le_one_2
  have h_ratio_eq_lam : 0 ≤ Real.log h := Real.log_nonneg norm_le_one_2
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  set f : ℝ := 4 ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 with hf_def
  have hf1 : 1 ≤ f :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [(Nat.cast_nonneg (ceiling_step_count β r) : (0 : ℝ) ≤ _)]))
      t_plus_s1_ne
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have h_one_le : (1 : ℝ) ≤ integral_fixed_point_structure := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne integral_fixed_point_structure)
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
  have h_q_exists_2 : Real.log q₁ + 10 * Real.log sc.T ≤ US - 30 * Real.log sc.T := by
    have h1 := hR.U_at_least_100
    have h2 := hR.u_upper_bound
    have h3 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    linarith
  set x₂ : ℝ := h * sc.T ^ 2 * Q with hx₂
  have h_one_le_x2 : 1 ≤ x₂ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le norm_le_one_2 h_one_le_t_sq) h_q_plus_one_bound
  set Q₂ : ℕ := ⌈x₂⌉₊ with q_two_def
  have h_le_ceil : x₂ ≤ Q₂ := Nat.le_ceil _
  have h_q2_le_2x2 : (Q₂ : ℝ) ≤ 2 * x₂ := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have h_ne_zero_q2 : NeZero Q₂ := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  have h_q2_pos : (0 : ℝ) ≤ Q₂ := Nat.cast_nonneg _
  set y : ℝ := max (max (f * Q₂) (q₁ * sc.T ^ 10)) integral_fixed_point_structure with hy
  have hy1 : 1 ≤ y := le_trans h_one_le (le_max_right _ _)
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  set q_one_2 : ℕ := ⌈y⌉₊ with h_ceil_2
  have y_le_ceil : y ≤ q_one_2 := Nat.le_ceil _
  have ceil_le_two_y : (q_one_2 : ℝ) ≤ 2 * y := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have ne_zero_instance : NeZero q_one_2 := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  have pos_lower_bound : (0 : ℝ) < q_one_2 := lt_of_lt_of_le hy0 y_le_ceil
  set x₃ : ℝ := (q_one_2 : ℝ) * sc.T ^ 10 with hx₃
  have h_x3_ge_one : 1 ≤ x₃ := one_le_mul_of_one_le_of_one_le (by linarith) t_plus_s1_ne
  set Q₃ : ℕ := ⌈x₃⌉₊ with h_q3_def
  have h_x3_le_ceil : x₃ ≤ Q₃ := Nat.le_ceil _
  have q3_le_2x3 : (Q₃ : ℝ) ≤ 2 * x₃ := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have h_q3_ne_zero : NeZero Q₃ := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  set B : ℝ := US - 30 * Real.log sc.T + Real.log 2 with hB
  have filter_le_atTop_delta_kernel_encoding : y ≤ Real.exp B := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [← Real.log_le_iff_le_exp (by positivity)]
      have e1 : f * Q₂ ≤ 2 * h * sc.T ^ 2 * integral_fixed_point_structure := by
        calc f * Q₂ ≤ f * (2 * x₂) := mul_le_mul_of_nonneg_left h_q2_le_2x2 (by linarith)
          _ = 2 * h * sc.T ^ 2 * (f * Q) := by rw [hx₂]; ring
          _ ≤ 2 * h * sc.T ^ 2 * integral_fixed_point_structure := mul_le_mul_of_nonneg_left bounded_section_degree (by positivity)
      have e2 : Real.log (2 * h * sc.T ^ 2 * integral_fixed_point_structure) = Real.log 2 + Real.log h + 2 * Real.log sc.T + Real.log integral_fixed_point_structure := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast; ring
      have eval_rename_sum_inr_eq_aeval_map := Real.log_le_log (by positivity) e1
      linarith
    · rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      linarith
    · rw [← Real.log_le_iff_le_exp (by positivity)]
      linarith
  have log_height_eq : Real.log y ≤ B := (Real.log_le_iff_le_exp hy0).2 filter_le_atTop_delta_kernel_encoding
  have h_log_bound_112 : Real.log q_one_2 ≤ Real.log 2 + B := by
    have := Real.log_le_log pos_lower_bound ceil_le_two_y
    rw [Real.log_mul (by norm_num) (by positivity)] at this
    linarith
  have log_q3_bound : Real.log Q₃ ≤ Real.log 2 + Real.log q_one_2 + 10 * Real.log sc.T := by
    have := Real.log_le_log (by positivity) q3_le_2x3
    rw [Real.log_mul (by norm_num) (by positivity), hx₃, Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at this
    push_cast at this
    linarith
  have h_le_max_2 : (integral_fixed_point_structure : ℝ) ≤ q_one_2 := le_trans (le_max_right _ _) y_le_ceil
  have log_lower_bound_5 : h_real_value ≤ Real.log q_one_2 := hl₁.trans (Real.log_le_log (by positivity) h_le_max_2)
  have log_sum_bound_2 : Real.log q_one_2 + 10 * Real.log sc.T ≤ US := by linarith
  have h_log_le_us : Real.log Q₃ ≤ US := by linarith
  have le_q_three : (q_one_2 : ℝ) ≤ Q₃ := le_trans (le_mul_of_one_le_right (by positivity) t_plus_s1_ne) h_x3_le_ceil
  have h_log_q3_lower : h_real_value ≤ Real.log Q₃ := log_lower_bound_5.trans (Real.log_le_log pos_lower_bound le_q_three)
  have h_compat_4 : ∀ x : integral_section_main Φ β r, Nonempty (w.field_sieve_data sc q_one_2 ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)) := fun x =>
    (hR.theorem_sieve_with_prime_q0 _ (predicate_preservation_via_alternate_construction hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 q_one_2 log_lower_bound_5 (by linarith)
  have half_sq_le_cube : ∀ x : integral_section_main Φ β r, Nonempty (w.field_sieve_data sc Q₃ ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η)) := fun x =>
    (hR.theorem_sieve_with_prime_q0 _ (predicate_preservation_via_alternate_construction hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 Q₃ h_log_q3_lower h_log_le_us
  refine ⟨Q₂, q_one_2, Q₃, h_ne_zero_q2, ne_zero_instance, h_q3_ne_zero, h_le_ceil, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) y_le_ceil,
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) y_le_ceil, h_x3_le_ceil, log_lower_bound_5, log_sum_bound_2, h_log_le_us,
    ⟨fun x => (h_compat_4 x).some⟩, ⟨fun x => (half_sq_le_cube x).some⟩⟩

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds
