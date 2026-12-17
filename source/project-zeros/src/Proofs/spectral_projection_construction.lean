module

public import Proofs.lattice_encoding_bounds
public import Proofs.filtered_coefficients
public import Proofs.sieve_weighted_indicator
public import Proofs.weighted_integral_cone


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.theta_log_denominator_bounds.spectral_gap_construction

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.sieve_construction_estimates

theorem spectral_gap_uniqueness {g : Parameters} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.pairing_map i) (h' : μ ∈ g.pairing_map i') : i = i' := by
  simp only [additive_combinatorics_sieve.Parameters.pairing_map, Set.mem_Ioc] at h h'
  by_contra kernel_nonzero_2
  rcases lt_or_gt_of_ne kernel_nonzero_2 with hlt | hlt
  · have hc : (i : ℝ) + 1 ≤ i' := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (i' * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.h_eta_pos_4.le)) g.beta_pos_x.le
    linarith [h.2, h'.1]
  · have hc : (i' : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hlt
    have : g.β * Real.exp ((i' + 1) * g.η) ≤ g.β * Real.exp (i * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.h_eta_pos_4.le)) g.beta_pos_x.le
    linarith [h.1, h'.2]

theorem spectral_projection_value {g : Parameters} (f : ℕ → ℕ) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.pairing_map i) (j : ℕ) :
    normalization_structure.weighted_indicator_sum_sieve_approximation_2 g f j μ = if j < f i then 1 else 0 := by
  simp only [normalization_structure.weighted_indicator_sum_sieve_approximation_2]
  rw [Finset.sum_eq_single i]
  · by_cases hj : j < f i <;> simp [hj, hμ]
  · intro b _ hb
    have hb' : μ ∉ g.pairing_map b := fun hb' => hb (spectral_gap_uniqueness hb' hμ)
    simp [hb']
  · intro hi'
    exact absurd (Finset.mem_range.mpr hi) hi'

theorem spectral_projection_zero_outside {g : Parameters} (f : ℕ → ℕ) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.pairing_map i) (j : ℕ) :
    normalization_structure.weighted_indicator_sum_sieve_approximation_2 g f j μ = 0 := by
  simp only [normalization_structure.weighted_indicator_sum_sieve_approximation_2]
  refine Finset.sum_eq_zero fun i hi => ?_
  have := hμ i (Finset.mem_range.mp hi)
  simp [this]

theorem spectral_construction_properties {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_bound : η ≤ 1 / 50) {m n : ℕ} (hmn : m ≤ n) (i₀ uniform_zero_bound : ℕ)
    (h_coeff_integrality : uniform_zero_bound = ⌈Real.log 2 / η⌉₊) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (normalization_structure.weighted_indicator_sum_sieve_approximation_2 (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound) fun i => if i ∈ weighted_indicator_approximation.filtered_index_finset η i₀ uniform_zero_bound then m else 0) ∧
      (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).consistent_weighting (normalization_structure.weighted_indicator_sum_sieve_approximation_2 (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound) fun i => if i ∈ weighted_indicator_approximation.filtered_index_finset η i₀ uniform_zero_bound then m else 0) ∧
      (∀ j μ, (normalization_structure.weighted_indicator_sum_sieve_approximation_2 (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound) fun i => if i ∈ weighted_indicator_approximation.filtered_index_finset η i₀ uniform_zero_bound then m else 0) j μ ≤ 1) ∧
      ∀ j μ, (normalization_structure.weighted_indicator_sum_sieve_approximation_2 (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound) fun i => if i ∈ weighted_indicator_approximation.filtered_index_finset η i₀ uniform_zero_bound then m else 0) j μ ≠ 0 → (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).β < μ ∧ μ < 3 * h := by
  have hfm : ∀ i, (fun i => if i ∈ weighted_indicator_approximation.filtered_index_finset η i₀ uniform_zero_bound then m else 0) i ≤ m := by
    intro i
    simp only
    split_ifs <;> omega
  have hle : ∀ j μ, (normalization_structure.weighted_indicator_sum_sieve_approximation_2 (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound) fun i => if i ∈ weighted_indicator_approximation.filtered_index_finset η i₀ uniform_zero_bound then m else 0) j μ ≤ 1 := by
    intro j μ
    by_cases hμ : ∃ i < (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).K, μ ∈ (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).pairing_map i
    · obtain ⟨i, hi, h_is_integral_8⟩ := hμ
      rw [spectral_projection_value _ hi h_is_integral_8]
      split_ifs <;> simp
    · push_neg at hμ
      rw [spectral_projection_zero_outside _ hμ]
      exact zero_le_one
  refine ⟨⟨fun j => ?_, ⟨1, hle⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i hi μ hμ μ' hμ' => ?_,
    fun j μ hμ => spectral_projection_zero_outside _ hμ j⟩, hle, fun j μ kernel_nonzero_2 => ?_⟩
  · show Measurable fun μ => ∑ i ∈ Finset.range (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).K, _
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases hc : j < (fun i => if i ∈ weighted_indicator_approximation.filtered_index_finset η i₀ uniform_zero_bound then m else 0) i
    · simp only [hc, if_true]
      exact measurable_const.indicator (by simp only [additive_combinatorics_sieve.Parameters.pairing_map]; exact measurableSet_Ioc)
    · simp only [hc, if_false]
      exact measurable_const
  · by_cases hμ : ∃ i < (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).K, μ ∈ (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).pairing_map i
    · obtain ⟨i, hi, h_is_integral_8⟩ := hμ
      rw [spectral_projection_value _ hi h_is_integral_8, spectral_projection_value _ hi h_is_integral_8]
      split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | omega
    · push_neg at hμ
      rw [spectral_projection_zero_outside _ hμ, spectral_projection_zero_outside _ hμ]
  · funext μ
    simp only [normalization_structure.weighted_indicator_sum_sieve_approximation_2, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < (fun i => if i ∈ weighted_indicator_approximation.filtered_index_finset η i₀ uniform_zero_bound then m else 0) i := by
      have := hfm i
      omega
    simp [this]
  · rw [spectral_projection_value _ hi hμ, spectral_projection_value _ hi hμ']
  · by_cases hμ : ∃ i < (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).K, μ ∈ (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).pairing_map i
    · obtain ⟨i, hi, h_is_integral_8⟩ := hμ
      simp only [additive_combinatorics_sieve.Parameters.pairing_map, Set.mem_Ioc] at h_is_integral_8
      have hβ := (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).beta_pos_x
      have h_cc_nonzero : (0 : ℝ) ≤ (i : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
      constructor
      · exact lt_of_le_of_lt (le_mul_of_one_le_right hβ.le (Real.one_le_exp h_cc_nonzero)) h_is_integral_8.1
      · have h_dim_extension : ((i : ℝ) + 1) ≤ ((i₀ + uniform_zero_bound : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
        have h1 : (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).β * Real.exp  ((i + 1) * η) ≤
            (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).β * Real.exp (((i₀  + uniform_zero_bound : ℕ) : ℝ) * η) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_dim_extension hη.le)) hβ.le
        have h2 : (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).β * Real.exp  (((i₀ + uniform_zero_bound : ℕ) : ℝ) * η) = h * Real.exp (uniform_zero_bound * η) := by
          show h * Real.exp (-((i₀ : ℝ) * η)) * Real.exp (((i₀         + uniform_zero_bound : ℕ) : ℝ) * η) = h * Real.exp (uniform_zero_bound * η)
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring
        have h_ceil_bound_17 : (uniform_zero_bound : ℝ) < Real.log 2 / η + 1 := by
          rw [h_coeff_integrality]
          exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg       (by norm_num)) hη.le)
        have h_mul_eta_le_log : (uniform_zero_bound : ℝ) * η < Real.log 2 + η := by
          have := mul_lt_mul_of_pos_right h_ceil_bound_17 hη
          rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at          this
        have log_three_half : 1 / 3 ≤ Real.log (3 / 2) := by
          have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ)         < 3 / 2 by norm_num)
          norm_num at this ⊢
          linarith
        have h_constants_bound : Real.log 3 = Real.log 2 + Real.log (3 / 2)      := by
          rw [← Real.log_mul (by norm_num) (by norm_num)]
          norm_num
        have hlt : (uniform_zero_bound : ℝ) * η < Real.log 3 := by linarith
        have h3 : Real.exp (uniform_zero_bound * η) < 3 := by
          calc Real.exp (uniform_zero_bound * η) < Real.exp (Real.log 3) := Real.exp_lt_exp.mpr hlt
            _ = 3 := Real.exp_log (by norm_num)
        have h4 : h * Real.exp (uniform_zero_bound * η) < 3 * h := by nlinarith
        have h5 : μ ≤ (make_decay_params h η hh hη eta_bound i₀ uniform_zero_bound).β * Real.exp ((i + 1) * η) := h_is_integral_8.2
        linarith
    · push_neg at hμ
      exact absurd (spectral_projection_zero_outside _ hμ j) kernel_nonzero_2

end spectral_character_approximation.Base.theta_log_denominator_bounds.spectral_gap_construction
