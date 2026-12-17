module

public import Proofs.bounded_index_compression_2

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression

open spectral_character_approximation.main_sieve_estimate

theorem monotone_in_b_bounded_index_compression_2 {h β : ℝ} {r : ℕ} (hh : 0 < h) {b b' : ℝ} (h_place_height : b ≤ b') {l : ℕ}
    (hl : l ≤ ceiling_step_count β r) (μ : ℝ) :
    calculate_ratio_term h β r b (r * b) l μ ≤ calculate_ratio_term h β r b' (r * b') l μ := by
  have ha : 0 < scaled_height h := by unfold scaled_height; positivity
  have hden : 0 ≤ 3 * scaled_height h * (total_step_count β r : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) ha.le) (Nat.cast_nonneg _)
  unfold calculate_ratio_term
  apply div_le_div_of_nonneg_right _ hden
  have hl' : (l : ℝ) ≤ ceiling_step_count β r := by exact_mod_cast hl
  have h_last_bound_3 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set a := scaled_height h
  set r' := (ceiling_step_count β r : ℝ)
  have hd : 0 ≤ a * (b' - b) := mul_nonneg ha.le (by linarith)
  have hm1 : min (a * b) μ ≤ min (a * b') μ := min_le_min_right μ (by nlinarith)
  have exponential_inverse_for_level_two : min (a * b') μ ≤ min (a * b) μ + a * (b' - b) := by
    rcases le_total (a * b) μ with h1 | h1
    · rw [min_eq_left h1]
      have := min_le_left (a * b') μ
      linarith
    · rw [min_eq_right h1]
      have := min_le_right (a * b') μ
      linarith
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hT
  set T' := max 0 (6 * min (a * b') μ - 3 * a * b' - 2 * μ) with hT'
  have valuation_subring_integral : 0 ≤ T := le_max_left _ _
  have h_prod_measure : 0 ≤ T' := le_max_left _ _
  have hg : 6 * min (a * b) μ - 3 * a * b - 2 * μ ≤ T := le_max_right _ _
  have hg' : 6 * min (a * b') μ - 3 * a * b' - 2 * μ ≤ T' := le_max_right _ _
  have hD1 : T' ≤ T + 3 * (a * (b' - b)) := by
    apply max_le (by linarith)
    nlinarith
  have local_cont_diff_congruence_2 : T ≤ T' + 3 * (a * (b' - b)) := by
    apply max_le (by linarith)
    nlinarith
  have key : -(3 * (a * (b' - b))) * r' ≤ 2 * ((T' - T) * (r' / 2 - l)) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 3 * (a * (b' - b)) + (T' - T)) (by linarith : 0 ≤ r' - l),
      mul_nonneg (by linarith : 0 ≤ 3 * (a * (b' - b)) - (T' - T)) h_last_bound_3]
  have h_linear_map_2 : 3 * a * ((r : ℝ) * b' + r' * b' / 2) - 3 * a * ((r : ℝ) * b + r' * b / 2) =
      3 * r * (a * (b' - b)) + 3 * (a * (b' - b)) * (r' / 2) := by ring
  nlinarith [mul_nonneg hr0 hd]

theorem bounded_by_one_bounded_index_compression_2 {h β : ℝ} {r : ℕ} (hh : 0 < h) (hr : 1 ≤ r) {b : ℝ} (hb1 : b ≤ 1)
    {l : ℕ} (hl : l ≤ ceiling_step_count β r) (μ : ℝ) : calculate_ratio_term h β r b (r * b) l μ ≤ 1 := by
  have ha : 0 < scaled_height h := by unfold scaled_height; positivity
  have hρ : (total_step_count β r : ℝ) = ceiling_step_count β r + 2 * r := by unfold total_step_count; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h_ne_zero_4 : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have hden : 0 < 3 * scaled_height h * (total_step_count β r : ℝ) := by
    rw [hρ]
    exact mul_pos (mul_pos (by norm_num) ha) (by linarith)
  unfold calculate_ratio_term
  rw [div_le_one hden, hρ]
  have hl' : (l : ℝ) ≤ ceiling_step_count β r := by exact_mod_cast hl
  have h_last_bound_3 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set a := scaled_height h
  set r' := (ceiling_step_count β r : ℝ)
  set T := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) with hT
  have valuation_subring_integral : 0 ≤ T := le_max_left _ _
  have hab : a * b ≤ a := by nlinarith
  have last_component_8 : T ≤ a := by
    apply max_le ha.le
    have := min_le_left (a * b) μ
    have := min_le_right (a * b) μ
    linarith
  have h1 : T * (r' / 2 - l) ≤ a * (r' / 2) := by nlinarith
  have h2 : 3 * a * ((r : ℝ) * b + r' * b / 2) ≤ 3 * a * (r + r' / 2) := by nlinarith
  nlinarith

theorem ratio_term_vanishes_at_zero {h β : ℝ} {r : ℕ} (l : ℕ) {μ : ℝ} (hμ : 0 < μ) : calculate_ratio_term h β r 0 0 l μ = 0 := by
  unfold calculate_ratio_term
  have hm : max 0 (6 * min (scaled_height h * 0) μ - 3 * scaled_height h * 0 - 2 * μ) = 0 := by
    rw [mul_zero, min_eq_left hμ.le]
    exact max_eq_left (by linarith)
  rw [hm]
  simp

theorem eq_scaled {h η β : ℝ} {r : ℕ} (ω : grid_function_type) (l j : ℕ) (k : ℤ) :
    map_to_nnreal h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k =
      (calculate_ratio_term h β r (ω j k) (r * ω j k) l (exponential_scale h η k)).toNNReal := by
  simp [map_to_nnreal]

theorem zero_at_zero_weight {h η β : ℝ} {r : ℕ} (hh : 0 < h) {ω : grid_function_type} {l j : ℕ} {k : ℤ} (h0 : ω j k = 0) :
    map_to_nnreal h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k = 0 := by
  rw [eq_scaled, h0]
  have hμ : 0 < exponential_scale h η k := by unfold exponential_scale; positivity
  simp only [NNReal.coe_zero, mul_zero]
  rw [ratio_term_vanishes_at_zero l hμ]
  simp

theorem bounded_by_one_bounded_index_compression_3 {h η β : ℝ} {r : ℕ} (hh : 0 < h) (hr : 1 ≤ r) {ω : grid_function_type} {l j : ℕ} {k : ℤ}
    (hl : l ≤ ceiling_step_count β r) (h1 : ω j k ≤ 1) :
    map_to_nnreal h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k ≤ 1 := by
  rw [eq_scaled, Real.toNNReal_le_one]
  exact bounded_by_one_bounded_index_compression_2 hh hr (by exact_mod_cast h1) hl _

theorem antitone_in_j_bounded_index_compression_2 {h η β : ℝ} {r : ℕ} (hh : 0 < h) {ω : grid_function_type} {l j : ℕ} {k : ℤ}
    (hl : l ≤ ceiling_step_count β r) (hs : ω (j + 1) k ≤ ω j k) :
    map_to_nnreal h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l (j + 1) k ≤
      map_to_nnreal h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k := by
  rw [eq_scaled, eq_scaled]
  exact Real.toNNReal_le_toNNReal
    (monotone_in_b_bounded_index_compression_2 hh (by exact_mod_cast hs) hl _)

theorem kernel_bounded_by_one_step_function_properties_3 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : sieve_construction_estimates.op_a r η k₀ i j k ≤ 1 := by
  unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  all_goals simp

theorem antitone_in_j_bounded_index_compression_3 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) :
    sieve_construction_estimates.op_a r η k₀ i (j + 1) k ≤ sieve_construction_estimates.op_a r η k₀ i j k := by
  unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
  split_ifs with h1 h2 h3 h4
  · apply Real.toNNReal_le_toNNReal
    have : ((i : ℝ) + j) / r ≤ ((i : ℝ) + (j + 1 : ℕ)) / r :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg r)
    linarith
  all_goals first | exact le_rfl | exact bot_le | (exfalso; omega)

theorem zero_for_large_j {r : ℕ} (hr : 1 ≤ r) (η : ℝ) (k₀ : ℤ) (i : ℕ) {j : ℕ} (hj : r ≤ j) (k : ℤ) :
    sieve_construction_estimates.op_a r η k₀ i j k = 0 := by
  unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
  split_ifs with h1 h2 h3
  · apply Real.toNNReal_of_nonpos
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have : (1 : ℝ) ≤ ((i : ℝ) + j) / r := by
      rw [le_div_iff₀ hr0, one_mul]
      have : (r : ℝ) ≤ j := by exact_mod_cast hj
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    linarith
  all_goals first | rfl | (exfalso; omega)

theorem positive_bounded_index_compression {η : ℝ} (hη : 0 < η) : 0 < log_two_over_eta_ceil η := by
  unfold log_two_over_eta_ceil
  exact Int.ceil_pos.2 (div_pos (Real.log_pos (by norm_num)) hη)

theorem nonzero_coeff_index_bounds_bounded_index_compression {r : ℕ} {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) {i j : ℕ} {k : ℤ}
    (kernel_nonzero_2 : sieve_construction_estimates.op_a r η k₀ i j k ≠ 0) : k₀ ≤ k ∧ k < log_two_over_eta_ceil η := by
  unfold sieve_construction_estimates.op_a at kernel_nonzero_2
  split_ifs at kernel_nonzero_2 with h1 h2 h3
  · exact ⟨hk₀.trans h1.1, h1.2⟩
  · exact ⟨h2.1, h2.2.trans (positive_bounded_index_compression hη)⟩
  · exact absurd rfl kernel_nonzero_2
  · exact absurd rfl kernel_nonzero_2

theorem lifted_poly_coefficient_bound {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η)
    (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) {local_embedding : Φ × Fin (r + 1) → grid_function_type}
    (coeff_gap_bound : ∀ α j k, (local_embedding α j k : ℝ) ≤ r * ((local_embedding α j k : ℝ) - local_embedding α (j + 1) k))
    (hle : ∀ α j k, local_embedding α j k ≤ sieve_construction_estimates.op_a r η k₀ α.2 j k) (x : integral_section_main Φ β r) :
    (apply_scaled_map (β := β) h η local_embedding x).valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hl : (x.2 : ℕ) ≤ ceiling_step_count β r := Nat.lt_succ_iff.1 x.2.isLt
  have hs : ∀ j k, local_embedding x.1 (j + 1) k ≤ local_embedding x.1 j k := by
    intro j k
    have h1 := coeff_gap_bound x.1 j k
    have h2 : (0 : ℝ) ≤ local_embedding x.1 j k := NNReal.coe_nonneg _
    have h3 : ((local_embedding x.1 (j + 1) k : ℝ≥0) : ℝ) ≤ local_embedding x.1 j k := by
      by_contra hc
      have hc' := not_le.1 hc
      nlinarith
    exact_mod_cast h3
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_,
    fun j k kernel_nonzero_2 => ?_⟩
  · exact antitone_in_j_bounded_index_compression_2 hh hl (hs j k)
  · exact bounded_by_one_bounded_index_compression_3 hh hr hl ((hle _ _ _).trans (kernel_bounded_by_one_step_function_properties_3 _ _ _ _ _ _))
  · apply zero_at_zero_weight hh
    exact le_antisymm ((hle _ _ _).trans (zero_for_large_j hr η k₀ _ hj k).le) bot_le
  · have h0 : local_embedding x.1 j k ≠ 0 := fun h0 => kernel_nonzero_2 (zero_at_zero_weight hh h0)
    have h1 : sieve_construction_estimates.op_a r η k₀ x.1.2 j k ≠ 0 := fun h1 =>
      h0 (le_antisymm (h1 ▸ hle _ _ _) bot_le)
    exact nonzero_coeff_index_bounds_bounded_index_compression hη hk₀ h1

theorem bounded_coefficient_property_small_beta {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hh : 0 < h) (hη : 0 < η) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 20) (hr : 1 ≤ r) (hk₀ : k₀ ≤ 0) (x : integral_section_main Φ β r) :
    (compute_scaled_config (β := β) h η k₀ x).valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := by
  have hl : (x.2 : ℕ) ≤ ceiling_step_count β r := Nat.lt_succ_iff.1 x.2.isLt
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, fun j k => ?_, fun j k hj => ?_,
    fun j k kernel_nonzero_2 => ?_⟩
  · by_cases hI : exponential_in_beta_band h η β k
    · simp only [compute_scaled_config, conditional_transform, hI, ↓reduceIte]
      exact antitone_in_j_bounded_index_compression_2 hh hl (antitone_in_j_bounded_index_compression_3 _ _ _ _ _ _)
    · simp only [compute_scaled_config, conditional_transform, hI, ↓reduceIte]
      split_ifs <;> first | exact le_rfl | exact bot_le | (exfalso; omega)
  · simp only [compute_scaled_config, conditional_transform]
    split_ifs with hI hW hj
    · exact bounded_by_one_bounded_index_compression_3 hh hr hl (kernel_bounded_by_one_step_function_properties_3 _ _ _ _ _ _)
    · rw [Real.toNNReal_le_one]
      have hρ : (total_step_count β r : ℝ) = ceiling_step_count β r + 2 * r := by unfold total_step_count; push_cast; ring
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have h_ne_zero_4 : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
      rw [div_le_one (by rw [hρ]; linarith), hρ]
      nlinarith [mul_nonneg hβ.le h_ne_zero_4]
    all_goals simp
  · simp only [compute_scaled_config, conditional_transform]
    split_ifs with hI hW hj'
    · exact zero_at_zero_weight hh (zero_for_large_j hr η k₀ _ hj k)
    all_goals first | rfl | (exfalso; omega)
  · simp only [compute_scaled_config, conditional_transform] at kernel_nonzero_2
    split_ifs at kernel_nonzero_2 with hI hW
    · obtain ⟨-, transition_matrix_existence, from_membership⟩ := interval_membership_properties hh hη hβ' hI
      exact ⟨hk₀.trans transition_matrix_existence, from_membership⟩
    all_goals first | exact hW | exact absurd rfl kernel_nonzero_2

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression
