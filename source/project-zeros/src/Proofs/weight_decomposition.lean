module

public import Proofs.weight_profile_sieve
public import Proofs.weight_sieve_construction
public import Proofs.piecewise_linear_weight_sums
public import Proofs.frequency_window_major_arc

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates

open Classical

theorem weight_split_sum (a : grid_function_type) (θ : ℝ≥0) (η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) :
    grid_function_type.wt (cap_at_threshold a θ) η m k₀ k₁ + grid_function_type.wt (subtract_threshold_sieve_construction_estimates a θ) η m k₀ k₁ = grid_function_type.wt a η m k₀ k₁ := by
  simp only [grid_function_type.wt, ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [← NNReal.coe_add]
  congr 1
  simp only [cap_at_threshold, subtract_threshold_sieve_construction_estimates]
  rw [add_comm]
  exact tsub_add_min

theorem weight_nonneg_counting_estimate_sieve (a : grid_function_type) {η : ℝ} (hη : 0 ≤ η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ grid_function_type.wt a η m k₀ k₁ := by
  unfold grid_function_type.wt
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _)
    (sub_nonneg.2 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hη)))

theorem weight_exp_upper_bound (a : grid_function_type) (ha : ∀ j k, a j k ≤ 1) {η : ℝ} (hη : 0 ≤ η) (m : ℕ) {k₁ : ℤ} (hk : 0 ≤ k₁) :
    grid_function_type.wt a η m 0 k₁ ≤ m * (Real.exp (k₁ * η) - 1) := by
  have hd : ∀ k : ℤ, 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) := fun k =>
    sub_nonneg.2 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hη))
  have telescoping_valuation_bound : ∑ k ∈ Finset.Ico (0 : ℤ) k₁, (Real.exp ((k + 1) * η) - Real.exp (k * η)) =
      Real.exp (k₁ * η) - 1 := by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have h_zero_locus_prop : Finset.Ico (0 : ℤ) n = (Finset.range n).image (fun i : ℕ => (i : ℤ)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨h0, h1⟩
        exact ⟨k.toNat, by omega, by omega⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [h_zero_locus_prop, Finset.sum_image (fun b _ c _ h => by exact_mod_cast h)]
    have := Finset.sum_range_sub (fun i : ℕ => Real.exp (i * η)) n
    simp only [Nat.cast_add, Nat.cast_one, Int.cast_natCast, Nat.cast_zero, zero_mul, Real.exp_zero] at this ⊢
    exact this
  unfold grid_function_type.wt
  calc ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico 0 k₁, (a j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))
      ≤ ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico 0 k₁, (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        exact mul_le_of_le_one_left (hd k) (by exact_mod_cast ha j k)
    _ = m * (Real.exp (k₁ * η) - 1) := by rw [telescoping_valuation_bound, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem weight_scaled_identity {η : ℝ} (hη : 0 < η) {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) {g : ℤ → ℕ} (hg : ∀ k, g k ≤ m)
    (hs : ∀ k, g k ≠ 0 → 0 ≤ k ∧ k < log_threshold_exponent η) {l : ℕ} (hl : l ≤ r) :
    10 * grid_function_type.wt (subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r g l) (1 / 2)) η m 0 (log_threshold_exponent η) =
      grid_function_type.wt (capped_linear_profile r g l) η r 0 ⌈Real.log 1.9 / η⌉ := by
  have key : ∀ j k, (10 : ℝ) * ((subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r g l) (1 / 2) j k : ℝ≥0) : ℝ) = (capped_linear_profile r g l j k : ℝ) := by
    intro j k
    rw [← identity_sieve_construction_estimates r hr g l hl]
    simp only [scalar_multiply_weight, NNReal.coe_mul, NNReal.coe_ofNat]
  have hzr : ∀ j k, r ≤ j → capped_linear_profile r g l j k = 0 := by
    intro j k hj
    simp only [capped_linear_profile]
    split_ifs
    · apply Real.toNNReal_eq_zero.2
      apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg r)
      have h1 : (r : ℝ) ≤ j := by exact_mod_cast hj
      have h2 := le_max_left (0 : ℝ) ((l : ℝ) + j + 1 - g k)
      have h3 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      linarith
    · rfl
  have h_z_pow_mem : ∀ j k, ¬ (0 ≤ k ∧ k < log_threshold_exponent η) → capped_linear_profile r g l j k = 0 := by
    intro j k hk
    have h0 : g k = 0 := by
      by_contra h
      exact hk (hs k h)
    simp [capped_linear_profile, h0]
  have hW : log_threshold_exponent η ≤ ⌈Real.log 1.9 / η⌉ := by
    unfold log_threshold_exponent
    exact Int.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) hη.le)
  have lhs : ∀ (j : ℕ) (k : ℤ), (10 : ℝ) * (((subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r g l) (1 / 2) j k : ℝ≥0) : ℝ) *
      (Real.exp ((k + 1) * η) - Real.exp (k * η))) =
      (capped_linear_profile r g l j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := fun j k => by
    rw [← mul_assoc, key]
  simp only [grid_function_type.wt, Finset.mul_sum, lhs]
  refine (Finset.sum_subset (fun x hx => Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hx) hrm))
    ?_).symm.trans ?_
  · intro j _ hj
    have hj' : r ≤ j := not_lt.1 fun h => hj (Finset.mem_range.2 h)
    exact Finset.sum_eq_zero fun k _ => by rw [hzr j k hj', NNReal.coe_zero, zero_mul]
  · refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_subset (Finset.Ico_subset_Ico_right hW) ?_
    intro k _ hk
    rw [h_z_pow_mem j k fun h => hk (Finset.mem_Ico.2 h), NNReal.coe_zero, zero_mul]

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework
