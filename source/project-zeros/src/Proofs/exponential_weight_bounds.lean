module

public import Proofs.box_approximation_construction
public import Proofs.weight_predicate_preservation

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_existence.exponential_interval_weight_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant spectral_character_approximation.main_sieve_estimate

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem exp_interval_membership (hh : 0 < h) (hη : 0 < η) {μ : ℝ} {k : ℤ}
    (h1 : h * Real.exp (k * η) < μ) (h2 : μ ≤ h * Real.exp ((k + 1) * η)) :
    μ ∈ exponential_interval_set h η k₀ ↔ index_in_range η k₀ k := by
  have exp_nilpotent_intertiner : ∀ {x y : ℝ}, x ≤ y → h * Real.exp (x * η) ≤ h * Real.exp (y * η) := fun hxy =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hη.le)) hh.le
  unfold exponential_interval_set index_in_range
  change (_ < μ ∧ μ ≤ _) ↔ _
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · by_contra hk
      have hk' : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast (by omega : k + 1 ≤ k₀)
      linarith [exp_nilpotent_intertiner hk']
    · by_contra hk
      have hk' : (log_two_over_eta_ceil η : ℝ) ≤ k := by exact_mod_cast (by omega : log_two_over_eta_ceil η ≤ k)
      linarith [exp_nilpotent_intertiner hk']
  · rintro ⟨hA, hB⟩
    refine ⟨?_, ?_⟩
    · have : (k₀ : ℝ) ≤ k := by exact_mod_cast hA
      linarith [exp_nilpotent_intertiner this]
    · have : (k : ℝ) + 1 ≤ log_two_over_eta_ceil η := by exact_mod_cast (by omega : k + 1 ≤ log_two_over_eta_ceil η)
      linarith [exp_nilpotent_intertiner this]

theorem upper_bound_exponential_interval_weight_bounds_2 (i j : ℕ) (k : ℤ) : sieve_construction_estimates.op_a r η k₀ i j k ≤ 1 := by
  unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  split_ifs <;> first
      | exact le_refl _
      | exact zero_le
      | exact zero_le_one
      | exact Real.toNNReal_le_one.mpr (by linarith)

theorem upper_bound_two_thirds_exponential_interval_weight_bounds (hN : large_params_struct h η β r k₀) {b : ℝ} (corollary_Q : 0 ≤ b) (hb1 : b ≤ 1) (l : ℕ) (μ : ℝ) :
    calculate_ratio_term h β r b (r * b) l μ ≤ 2 / 3 := by
  have ha : 0 < scaled_height h := by unfold scaled_height; linarith [hN.h_pos]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have h_ne_zero_4 : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have hρ : (total_step_count β r : ℝ) = ceiling_step_count β r + 2 * r := by unfold total_step_count; push_cast; ring
  have hden : 0 < 3 * scaled_height h * (total_step_count β r : ℝ) := by rw [hρ]; nlinarith
  have hab : 0 ≤ scaled_height h * b := mul_nonneg ha.le corollary_Q
  have h_last_bound_3 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  unfold calculate_ratio_term
  set M := max 0 (6 * min (scaled_height h * b) μ - 3 * scaled_height h * b - 2 * μ) with hM
  have omega1_relation : 0 ≤ M := le_max_left _ _
  have m_le_height : M ≤ scaled_height h * b :=
    max_le hab (by linarith [min_le_left (scaled_height h * b) μ, min_le_right (scaled_height h * b) μ])
  have h1 : M * ((ceiling_step_count β r : ℝ) / 2 - l) ≤ scaled_height h * b * ((ceiling_step_count β r : ℝ) / 2) :=
    calc M * ((ceiling_step_count β r : ℝ) / 2 - l) ≤ M * ((ceiling_step_count β r : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) omega1_relation
      _ ≤ scaled_height h * b * ((ceiling_step_count β r : ℝ) / 2) := mul_le_mul_of_nonneg_right m_le_height (by positivity)
  have h2 : scaled_height h * b * (3 * r + 2 * ceiling_step_count β r) ≤ scaled_height h * (3 * r + 2 * ceiling_step_count β r) := by
    have hb' : scaled_height h * b ≤ scaled_height h := by nlinarith
    exact mul_le_mul_of_nonneg_right hb' (by positivity)
  have h3 : 0 ≤ scaled_height h * r := by positivity
  rw [div_le_iff₀ hden, hρ]
  nlinarith [h1, h2, h3]

theorem upper_bound_exponential_interval_weight_bounds_3 (hN : large_params_struct h η β r k₀) (i l j : ℕ) (k : ℤ) :
    ((conditional_transform h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) l j k : ℝ≥0) : ℝ) ≤ 1 - 10 * η := by
  have eta_bound : 10 * η ≤ 1 / 200 := by linarith [hN.eta_bound_7, hN.beta_bound_4]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have h_ne_zero_4 : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have hρ : (total_step_count β r : ℝ) = ceiling_step_count β r + 2 * r := by unfold total_step_count; push_cast; ring
  have hb1 : (sieve_construction_estimates.op_a r η k₀ i j k : ℝ) ≤ 1 := by exact_mod_cast upper_bound_exponential_interval_weight_bounds_2 i j k
  unfold conditional_transform
  split_ifs with hI hW hj
  · unfold map_to_nnreal
    rw [Real.coe_toNNReal']
    refine max_le ?_ (by linarith)
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    linarith [upper_bound_two_thirds_exponential_interval_weight_bounds hN (NNReal.coe_nonneg (sieve_construction_estimates.op_a r η k₀ i j k)) hb1 l (exponential_scale h η k)]
  · rw [Real.coe_toNNReal']
    refine max_le ?_ (by linarith)
    have hden : 0 < 3 * (total_step_count β r : ℝ) := by rw [hρ]; linarith
    rw [div_le_iff₀ hden, hρ]
    nlinarith [mul_nonneg hN.beta_pos_x.le h_ne_zero_4]
  all_goals simp only [NNReal.coe_zero]; linarith

theorem weight_bound_by_three_times_product {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : large_params_struct h η β r k₀) (i : ℕ) (l : Fin (ceiling_step_count β r + 1)) (j : ℕ)
    (μ : ℝ) : upper_bound_function_main_sieve_estimate h η β r k₀ i l j μ ≤ ((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r * indicator_matrix_to_function h η r k₀ j μ := by
  classical
  have hh := hN.h_pos
  have hη := hN.h_eta_pos_4
  have ha : 0 < scaled_height h := by unfold scaled_height; linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have hρ : (total_step_count β r : ℝ) = ceiling_step_count β r + 2 * r := by unfold total_step_count; push_cast; ring
  have rho_pos : (0 : ℝ) < total_step_count β r := by rw [hρ]; positivity
  have h_a_eq_rho_a_prime : 0 < scaled_height h * total_step_count β r := mul_pos ha rho_pos
  have h_v_pos : 0 < 3 * scaled_height h * (total_step_count β r : ℝ) := by nlinarith
  have h_scaled_height_pos : 0 < 30 * scaled_height h * (total_step_count β r : ℝ) * η := by nlinarith
  have hl : (l : ℕ) ≤ ceiling_step_count β r := Nat.lt_succ_iff.mp l.isLt
  have h_theta_param_2 := predicate_preservation_via_indexed_construction hN i hl
  unfold upper_bound_function_main_sieve_estimate indicator_matrix_to_function grid_function_type.iterative_join
  by_cases hμ : 0 < μ
  · simp only [hμ, if_true]
    set k : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hk
    have hx : Real.log (μ / h) / η * η = Real.log (μ / h) := div_mul_cancel₀ _ hη.ne'
    have from_membership : (k : ℝ) < Real.log (μ / h) / η := by
      rw [hk]; push_cast; linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
    have transfer_prop_a : Real.log (μ / h) / η ≤ (k : ℝ) + 1 := by
      rw [hk]; push_cast; linarith [Int.le_ceil (Real.log (μ / h) / η)]
    have obtain_component : 0 < μ / h := div_pos hμ hh
    have h1 : h * Real.exp (k * η) < μ := by
      have hlt : (k : ℝ) * η < Real.log (μ / h) := by rw [← hx]; exact mul_lt_mul_of_pos_right from_membership hη
      have he := Real.exp_lt_exp.mpr hlt
      rw [Real.exp_log obtain_component, lt_div_iff₀ hh] at he
      linarith
    have h2 : μ ≤ h * Real.exp ((k + 1) * η) := by
      have hle : Real.log (μ / h) ≤ ((k : ℝ) + 1) * η := by
        rw [← hx]; exact mul_le_mul_of_nonneg_right transfer_prop_a hη.le
      have he := Real.exp_le_exp.mpr hle
      rw [Real.exp_log obtain_component, div_le_iff₀ hh] at he
      linarith
    have h_ball_bound_2 : μ ∈ exponential_interval_set h η k₀ ↔ index_in_range η k₀ k := exp_interval_membership hh hη h1 h2
    by_cases h_nilpotent : j < r ∧ index_in_range η k₀ k
    · rw [if_pos h_nilpotent, if_pos h_nilpotent.1, Set.indicator_apply, if_pos (h_ball_bound_2.2 h_nilpotent.2)]
      have hP := upper_bound_exponential_interval_weight_bounds_3 hN i l j k
      rw [← NNReal.coe_le_coe]
      have hm := mul_le_mul_of_nonneg_left hP h_v_pos.le
      have h_div_le_one_2 : (((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r : ℝ) = 3 * scaled_height h * total_step_count β r := by
        unfold scaled_product_as_nonneg_real
        rw [Real.coe_toNNReal _ h_a_eq_rho_a_prime.le]
        push_cast
        ring
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, mul_one]
      rw [h_div_le_one_2, Real.coe_toNNReal _ h_v_pos.le, Real.coe_toNNReal _ h_scaled_height_pos.le]
      nlinarith [hm]
    · have hP0 : conditional_transform h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) l j k = 0 := by
        by_contra kernel_nonzero_2
        obtain ⟨hk₁, hk₂⟩ := h_theta_param_2.2.2.2 j k kernel_nonzero_2
        by_cases hj : j < r
        · exact h_nilpotent ⟨hj, hk₁, hk₂⟩
        · exact kernel_nonzero_2 (h_theta_param_2.2.2.1 j k (not_lt.mp hj))
      have hI0 : (if j < r then (exponential_interval_set h η k₀).indicator
          (fun _ => Real.toNNReal (30 * scaled_height h * total_step_count β r * η)) μ else 0) = 0 := by
        split_ifs with hj
        · rw [Set.indicator_apply, if_neg (fun hm => h_nilpotent ⟨hj, h_ball_bound_2.1 hm⟩)]
        · rfl
      rw [if_neg h_nilpotent, hP0, hI0]
      simp
  · have hI0 : (if j < r then (exponential_interval_set h η k₀).indicator
        (fun _ => Real.toNNReal (30 * scaled_height h * total_step_count β r * η)) μ else 0) = 0 := by
      split_ifs with hj
      · refine Set.indicator_apply_eq_zero.mpr fun hm => ?_
        have hA : h * Real.exp (k₀ * η) < μ := hm.1
        have := mul_pos hh (Real.exp_pos (k₀ * η))
        exact absurd (this.trans hA) hμ
      · rfl
    simp only [hμ, if_false, hI0]
    simp

end spectral_character_approximation.main_sieve_estimate.main_approximation_existence.exponential_interval_weight_bounds
