module

public import Proofs.step_count_height_bounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression

open spectral_character_approximation.main_sieve_estimate

theorem lower_bound_bounded_index_compression (β : ℝ) (r : ℕ) : 60 * (r : ℝ) / β ≤ ceiling_step_count β r := by
  unfold ceiling_step_count
  exact Nat.le_ceil _

theorem upper_bound_bounded_index_compression {β : ℝ} (hβ : 0 < β) (r : ℕ) : 6 * (r : ℝ) ≤ β * ceiling_step_count β r := by
  have h1 := (div_le_iff₀ hβ).1 (lower_bound_bounded_index_compression β r)
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

theorem combined_expression_inequality {h β : ℝ} {r : ℕ} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) {b : ℝ}
    (hb1 : b ≤ 1) (l : ℕ) {μ : ℝ} (hμ : scaled_height h * (1 + β) ≤ μ ∨ μ ≤ scaled_height h * (1 - β / 2)) :
    3 * scaled_height h * ((r : ℝ) * b + ceiling_step_count β r * b / 2) +
        max 0 (6 * min (scaled_height h * b) μ - 3 * scaled_height h * b - 2 * μ) * ((ceiling_step_count β r : ℝ) / 2 - l) ≤
      (2 - β / 2) * ceiling_step_count β r * scaled_height h := by
  have ha : 0 < scaled_height h := by unfold scaled_height; positivity
  have h_r_le_r_prime := upper_bound_bounded_index_compression hβ r
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_ne_zero_4 : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have h_last_bound_3 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set a := scaled_height h
  set r' := (ceiling_step_count β r : ℝ)
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)
  have valuation_subring_integral : 0 ≤ T := le_max_left _ _
  have h_t : T * (r' / 2 - l) ≤ T * (r' / 2) := by nlinarith
  have first_map_eq : 3 * a * ((r : ℝ) * b + r' * b / 2) ≤ 3 * a * (r + r' / 2) := by
    have : (r : ℝ) * b + r' * b / 2 ≤ r + r' / 2 := by nlinarith
    nlinarith
  rcases hμ with hμ | hμ
  · have hT : T ≤ a * (1 - 2 * β) := by
      apply max_le
      · nlinarith
      · have := min_le_left (a * b) μ
        nlinarith
    have : T * (r' / 2) ≤ a * (1 - 2 * β) * (r' / 2) := by nlinarith
    nlinarith
  · by_cases hc : 4 * μ - 3 * a * b ≤ 0
    · have hT : T ≤ 0 := by
        apply max_le le_rfl
        have := min_le_right (a * b) μ
        nlinarith
      have hT' : T = 0 := le_antisymm hT valuation_subring_integral
      rw [hT', zero_mul, add_zero]
      have ceiling_quotient_formula : 3 * (r : ℝ) + 3 * r' / 2 ≤ (2 - β / 2) * r' := by
        nlinarith [mul_le_mul_of_nonneg_right hβ' h_ne_zero_4]
      have degree_formula_local_embedding_approximation := mul_le_mul_of_nonneg_left ceiling_quotient_formula ha.le
      nlinarith
    · replace hc := not_le.mp hc
      have hT : T ≤ 4 * μ - 3 * a * b := by
        apply max_le hc.le
        have := min_le_right (a * b) μ
        nlinarith
      have h2 : T * (r' / 2) ≤ (4 * μ - 3 * a * b) * (r' / 2) := by nlinarith
      have h3 : 3 * a * ((r : ℝ) * b + r' * b / 2) + (4 * μ - 3 * a * b) * (r' / 2) =
          3 * a * b * r + 2 * μ * r' := by ring
      have h4 : 3 * a * b * r ≤ 3 * a * r := by
        have := mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ 3 * a * r)
        linarith
      have h5 : 2 * μ * r' ≤ 2 * (a * (1 - β / 2)) * r' := by nlinarith
      nlinarith

theorem bounded_by_bounded_index_compression {h β : ℝ} {r : ℕ} (hh : 0 < h) (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) {b : ℝ}
    (hb1 : b ≤ 1) (l : ℕ) {μ : ℝ} (hμ : scaled_height h * (1 + β) ≤ μ ∨ μ ≤ scaled_height h * (1 - β / 2)) :
    calculate_ratio_term h β r b (r * b) l μ ≤ fractional_weight β r := by
  have ha : 0 < scaled_height h := by unfold scaled_height; positivity
  have hρ : (total_step_count β r : ℝ) = ceiling_step_count β r + 2 * r := by unfold total_step_count; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have rho_pos : 0 < (total_step_count β r : ℝ) := by
    rw [hρ]; have : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
    linarith
  have hN := combined_expression_inequality (r := r) hh hβ hβ' hb1 l hμ
  unfold calculate_ratio_term fractional_weight
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (3 * scaled_height h * ((r : ℝ) * b + ceiling_step_count β r * b / 2) +
        max 0 (6 * min (scaled_height h * b) μ - 3 * scaled_height h * b - 2 * μ) * ((ceiling_step_count β r : ℝ) / 2 - l)) * (3 * total_step_count β r) ≤
      (2 - β / 2) * ceiling_step_count β r * scaled_height h * (3 * total_step_count β r) := by nlinarith
  linarith

theorem interval_membership_properties {h η β : ℝ} (hh : 0 < h) (hη : 0 < η) (hβ' : β ≤ 1 / 20) {k : ℤ} (hI : exponential_in_beta_band h η β k) :
    sieve_construction_estimates.exp_approximation_condition η β k ∧ 0 ≤ k ∧ k < log_two_over_eta_ceil η := by
  obtain ⟨h1, h2⟩ := hI
  unfold scaled_height at h1 h2
  unfold exponential_scale at h2
  have e1 : 7 / 5 * (1 - β) ≤ Real.exp (k * η) := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hh
    nlinarith
  have e2 : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β) := by
    by_contra hc
    have := mul_lt_mul_of_pos_left (not_le.1 hc) hh
    nlinarith
  have eval_rename_sum_inr_eq_aeval_map : Real.exp (k * η) < Real.exp ((k + 1) * η) := Real.exp_lt_exp.2 (by nlinarith)
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · by_contra hk
    have hk' : (k : ℝ) < 0 := by exact_mod_cast not_le.1 hk
    have : Real.exp (k * η) < 1 := by
      have := Real.exp_lt_exp.2 (show (k : ℝ) * η < 0 by nlinarith)
      rwa [Real.exp_zero] at this
    linarith
  · have h3 : (k + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 (by linarith)
    have h4 : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).2 h3
    have h5 : (k : ℝ) < (log_two_over_eta_ceil η : ℤ) := by
      unfold log_two_over_eta_ceil
      linarith [Int.le_ceil (Real.log 2 / η)]
    exact_mod_cast h5

theorem non_membership_disjunction {h η β : ℝ} (hh : 0 < h) (hη : 0 < η) (h_vanishing : η ≤ β / 100) (hβ' : β ≤ 1 / 20)
    {k : ℤ} (hI : ¬ exponential_in_beta_band h η β k) :
    scaled_height h * (1 + β) ≤ exponential_scale h η k ∨ exponential_scale h η k ≤ scaled_height h * (1 - β / 2) := by
  unfold exponential_in_beta_band at hI
  rcases not_and_or.1 hI with h1 | h1
  · right
    have ha : 0 < scaled_height h := by unfold scaled_height; positivity
    have exp_nilpotent_intertiner : Real.exp η ≤ 1 + β / 50 := by
      have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη]; linarith)
      rw [abs_of_pos hη] at this
      linarith [le_abs_self (Real.exp η - 1)]
    have hsplit : exponential_scale h η k = h * Real.exp (k * η) * Real.exp η := by
      unfold exponential_scale
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    rw [hsplit]
    have h2 : h * Real.exp (k * η) ≤ scaled_height h * (1 - β) := (not_le.1 h1).le
    have h3 : h * Real.exp (k * η) * Real.exp η ≤ scaled_height h * (1 - β) * (1 + β / 50) :=
      mul_le_mul h2 exp_nilpotent_intertiner (Real.exp_pos η).le (by nlinarith)
    have h4 : (1 - β) * (1 + β / 50) ≤ 1 - β / 2 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 ha.le
    nlinarith
  · left
    exact (not_le.1 h1).le

theorem nonneg_bounded_index_compression_2 (β : ℝ) (hβ' : β ≤ 1 / 20) (r : ℕ) : 0 ≤ fractional_weight β r := by
  unfold fractional_weight
  apply div_nonneg
  · have : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
    nlinarith
  · positivity

theorem toNNReal_subtraction {A θ : ℝ} (hθ : 0 ≤ θ) : A.toNNReal - θ.toNNReal = (A - θ).toNNReal := by
  rw [NNReal.sub_def, Real.coe_toNNReal _ hθ, Real.coe_toNNReal']
  rcases le_total A 0 with hA | hA
  · rw [max_eq_right hA, Real.toNNReal_of_nonpos (by linarith : (0 : ℝ) - θ ≤ 0),
      Real.toNNReal_of_nonpos (by linarith : A - θ ≤ 0)]
  · rw [max_eq_left hA]

theorem minus_toNNReal_identity_bounded_index_compression_2 {h η β : ℝ} {r : ℕ} {Φ : Type} (hh : 0 < h) (hη : 0 < η) (h_vanishing : η ≤ β / 100)
    (hβ : 0 < β) (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) {local_embedding : Φ × Fin (r + 1) → grid_function_type}
    (hle : ∀ α j k, local_embedding α j k ≤ 1) (heq : ∀ α j k, sieve_construction_estimates.exp_approximation_condition η β k → local_embedding α j k = sieve_construction_estimates.linear_decay_profile r α.2 j k)
    (x : integral_section_main Φ β r) (j : ℕ) (k : ℤ) :
    apply_scaled_map (β := β) h η local_embedding x j k - (fractional_weight β r).toNNReal = compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η x j k := by
  simp only [apply_scaled_map, scaled_map_function, map_to_nnreal, compute_shifted_sequence, exponential_nilpotent]
  split_ifs with hI
  · rw [heq _ _ _ (interval_membership_properties hh hη hβ' hI).1, toNNReal_subtraction (nonneg_bounded_index_compression_2 β hβ' r)]
    simp [sieve_construction_estimates.linear_decay_profile]
    rw [max_comm _ (0 : ℝ)]
  · apply tsub_eq_zero_of_le
    apply Real.toNNReal_le_toNNReal
    have hb : ((local_embedding x.1 j k : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hle _ _ _
    have := bounded_by_bounded_index_compression (r := r) hh hβ hβ' hr hb x.2 (non_membership_disjunction hh hη h_vanishing hβ' hI)
    simpa using this

theorem minus_toNNReal_identity_bounded_index_compression_3 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 20)
    (x : integral_section_main Φ β r) (j : ℕ) (k : ℤ) :
    compute_scaled_config (β := β) h η k₀ x j k - (fractional_weight β r).toNNReal = compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η x j k := by
  simp only [compute_scaled_config, conditional_transform, map_to_nnreal, compute_shifted_sequence, exponential_nilpotent]
  split_ifs with hI hW hj
  · obtain ⟨-, transition_matrix_existence, from_membership⟩ := interval_membership_properties hh hη hβ' hI
    have hom : sieve_construction_estimates.op_a r η k₀ x.1.2 j k = sieve_construction_estimates.linear_decay_profile r x.1.2 j k := by
      have h_one_le_k : k < ⌈Real.log 2 / η⌉ := from_membership
      unfold sieve_construction_estimates.op_a
      simp [transition_matrix_existence, h_one_le_k]
    rw [hom, toNNReal_subtraction (nonneg_bounded_index_compression_2 β hβ' r)]
    simp [sieve_construction_estimates.linear_decay_profile]
    rw [max_comm _ (0 : ℝ)]
  · apply tsub_eq_zero_of_le
    apply Real.toNNReal_le_toNNReal
    unfold fractional_weight
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
    nlinarith [mul_nonneg hβ.le this]
  · exact zero_tsub _
  · exact zero_tsub _

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression
