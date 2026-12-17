module
public import Proofs.weight_profile_sieve
public import Proofs.weight_sieve_construction
public import Proofs.frequency_window_major_arc

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates

open Classical

theorem support_bounded_by_log2_over_eta {σ₀ : Type} {η : ℝ} {m : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hg : exponential_growth_condition η m g) :
    ∀ α k, g α k ≠ 0 → 0 ≤ k ∧ k < log_threshold_exponent η := by
  intro α k hk
  obtain ⟨h1, h2⟩ := hg.2 α k hk
  have h_exp_val : (1.33 : ℝ) = 133 / 100 := by norm_num
  have one_point_four_seven : (1.47 : ℝ) = 147 / 100 := by norm_num
  have one_le_pow_eighteen : (1.8 : ℝ) = 9 / 5 := by norm_num
  rw [h_exp_val] at h1
  rw [one_point_four_seven] at h2
  have transition_matrix_existence : 0 < (k : ℝ) * η := by
    by_contra h
    push_neg at h
    have := Real.exp_le_exp.mpr h
    rw [Real.exp_zero] at this
    linarith
  have h_k_pos : (0 : ℝ) < k := by
    by_contra h
    push_neg at h
    nlinarith
  refine ⟨by exact_mod_cast h_k_pos.le, ?_⟩
  have hlt : ((k : ℝ) + 1) * η < Real.log 1.8 := by
    have := Real.log_lt_log (Real.exp_pos _) (show Real.exp (((k : ℝ) + 1) * η) < 1.8 by rw [one_le_pow_eighteen]; linarith)
    rwa [Real.log_exp] at this
  unfold log_threshold_exponent
  rw [Int.lt_ceil, lt_div_iff₀ hη]
  nlinarith

theorem support_finite_window_r {η : ℝ} {r m : ℕ} (hr : 1 ≤ r) {g : ℤ → ℕ} (hg : ∀ k, g k ≤ m)
    (hs : ∀ k, g k ≠ 0 → 0 ≤ k ∧ k < log_threshold_exponent η) (l : ℕ) : (piecewise_linear_weight_sieve_construction_estimates r g l).valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η) := by
  have key : ∀ n : ℕ, n ≤ 10 * r → (n : ℝ≥0) / (10 * r : ℝ≥0) ≤ 1 := fun n hn =>
    div_le_one_of_le₀ (by exact_mod_cast hn) (_root_.zero_le)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [piecewise_linear_weight_sieve_construction_estimates]
    split_ifs <;> first
      | exact le_refl _
      | exact _root_.zero_le
      | (exfalso; omega)
      | exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (_root_.zero_le)
  · intro j k
    simp only [piecewise_linear_weight_sieve_construction_estimates]
    split_ifs
    · exact key _ (by omega)
    · exact zero_le_one
  · intro j k hj
    simp only [piecewise_linear_weight_sieve_construction_estimates]
    rw [if_neg (by have := hg k; omega)]
  · intro j k kernel_nonzero_2
    simp only [piecewise_linear_weight_sieve_construction_estimates] at kernel_nonzero_2
    split_ifs at kernel_nonzero_2 with h
    · exact hs k (by omega)
    · exact absurd rfl kernel_nonzero_2

theorem log_threshold_bound {η : ℝ} {r : ℕ} (hη : 0 < η) (hr : 1 ≤ r) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) (i : ℕ) :
    (exponential_decay_weight r η k₀ i).valid_encoding_structure_conditional_midpoint_protocol r k₀ ⌈Real.log 2 / η⌉ := by
  have key : ∀ n : ℕ, n ≤ 5 * r → (n : ℝ≥0) / (5 * r : ℝ≥0) ≤ 1 := fun n hn =>
    div_le_one_of_le₀ (by exact_mod_cast hn) (_root_.zero_le)
  have hC : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos (by norm_num)) hη)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [exponential_decay_weight]
    split_ifs <;> first
      | exact le_refl _
      | exact _root_.zero_le
      | (exfalso; omega)
      | exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (_root_.zero_le)
  · intro j k
    simp only [exponential_decay_weight]
    split_ifs <;> first
      | exact le_refl _
      | exact zero_le_one
      | exact _root_.zero_le
      | exact key _ (by omega)
  · intro j k hj
    simp only [exponential_decay_weight]
    split_ifs <;> first
      | rfl
      | (exfalso; omega)
      | (rw [show r - (i + j) = 0 by omega]; simp)
  · intro j k kernel_nonzero_2
    simp only [exponential_decay_weight] at kernel_nonzero_2
    split_ifs at kernel_nonzero_2 <;> first
      | exact absurd rfl kernel_nonzero_2
      | exact ⟨by omega, by omega⟩

theorem lifted_family_satisfies_condition {cp η : ℝ} {m r : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hP : major_minor_arc_condition cp m η f)
    (hf : ∀ ℓ k, f ℓ k ≤ m) : exponential_growth_condition η m (fun α : constrained_pair_type m r Λ => shifted_function_by_pair f α) := by
  refine ⟨fun α k => ?_, fun α k kernel_nonzero_2 => ?_⟩
  · simp only [shifted_function_by_pair]
    have := hf α.1.1 k
    have := α.1.2.isLt
    omega
  · simp only [shifted_function_by_pair] at kernel_nonzero_2
    have rational_in_zmultiples_implies_zero : f α.1.1 k ≠ 0 := by
      have := α.1.2.isLt
      omega
    exact hP.2 _ _ rational_in_zmultiples_implies_zero

theorem lifted_family_lower_bound {cp η β : ℝ} {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hcp : 0 < cp) (hη : 0 < η)
    (eta_le_one : η ≤ 1 / 10000) (hβ : 0 < β) (one_le_exp_beta : β ≤ 1 / 500) (hP : major_minor_arc_condition cp m η f) :
    ∀ (α : constrained_pair_type m ⌊cp * m / 2⌋₊ Λ) (k : ℤ), exp_approximation_condition η β k → ⌊cp * m / 2⌋₊ ≤ shifted_function_by_pair f α k := by
  intro α k hk
  obtain ⟨hlo, hhi⟩ := hk
  have one_minus_s_sq : (1.4 : ℝ) = 7 / 5 := by norm_num
  have e1 : Real.exp (((k : ℝ) + 1) * η) = Real.exp ((k : ℝ) * η) * Real.exp η := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp ((k : ℝ) * η) = Real.exp (((k : ℝ) + 1) * η) * Real.exp (-η) := by
    rw [← Real.exp_add]; congr 1; ring
  have hneg : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have bound_monotone_exponent : Real.exp η ≤ 1 + 2 * η := by
    have h1 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp η * (1 - η) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hneg (Real.exp_pos _).le).trans h1.le
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_right hc (by linarith : (0 : ℝ) < 1 - η)
    nlinarith
  have hL : 1.4 * (1 - 1 / 400) ≤ Real.exp ((k : ℝ) * η) := by
    have ha : 7 / 5 * (1 - 1 / 500) ≤ Real.exp (((k : ℝ) + 1) * η) := by nlinarith
    have hb : (1 : ℝ) - 1 / 10000 ≤ Real.exp (-η) := by linarith
    have H_product_rule := mul_le_mul ha hb (by norm_num) (Real.exp_pos _).le
    rw [e2, one_minus_s_sq]
    linarith
  have hU : Real.exp (((k : ℝ) + 1) * η) ≤ 1.4 * (1 + 1 / 400) := by
    have hb : Real.exp ((k : ℝ) * η) ≤ 7 / 5 * (1 + 1 / 500) := by nlinarith
    have hc : Real.exp η ≤ 1 + 2 / 10000 := by linarith
    have H_product_rule := mul_le_mul hb hc (Real.exp_pos _).le (by norm_num)
    rw [e1, one_minus_s_sq]
    linarith
  have hf := hP.1 α.1.1 k hL hU
  have hr : (⌊cp * m / 2⌋₊ : ℝ) ≤ cp * m / 2 :=
    Nat.floor_le (div_nonneg (mul_nonneg hcp.le (Nat.cast_nonneg _)) (by norm_num))
  have radius_bound_2 : 2 * ⌊cp * m / 2⌋₊ ≤ f α.1.1 k := by
    have : ((2 * ⌊cp * m / 2⌋₊ : ℕ) : ℝ) ≤ (f α.1.1 k : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h_weyl_norm := α.2
  simp only [shifted_function_by_pair]
  omega

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework
