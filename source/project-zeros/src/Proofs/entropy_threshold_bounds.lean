module

public import Proofs.weight_sieve_construction
public import Proofs.frequency_window_major_arc
public import Proofs.parameter_threshold_bounds
public import Proofs.weight_decomposition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.threshold_construction_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.sieve_construction_estimates.main_existence_framework

open Classical

theorem construction_threshold_construction_bounds {c c' : ℕ} {Θ h η : ℝ} {sc : sieve_parameter_context} {n M M' : ℕ} (hs : parameter_constraints_construction_threshold_bounds_2 c Θ sc.T h sc.Y η n M)
    (hn : sc.n = n) (hc : c' ≤ c) (hM : M' ≤ M) : threshold_conditions c' Θ sc h η M' where
  ge := hs.ge
  pow_le := le_trans (pow_le_pow_right₀ (by linarith [hs.ge]) hc) hs.pow_le
  names := le_trans (Nat.cast_le.mpr hM) hs.names
  eta := hs.eta
  param_b_n_k_product := by rw [hn]; exact hs.param_b_n_k_product
  hT := hs.hT
  coeff_at_shifted_index := hs.coeff_at_shifted_index
  eta_le_s_neg_three := hs.eta_le_s_neg_three
  h_threshold_8 := by rw [hn]; exact hs.h_threshold_8

theorem exp_times_eta_le_two {η : ℝ} (hη : 0 < η) (eta_le_one : η ≤ 1 / 10000) : Real.exp (log_threshold_exponent η * η) ≤ 2 := by
  have h1 : (log_threshold_exponent η : ℝ) ≤ Real.log 1.8 / η + 1 := by
    unfold log_threshold_exponent; exact (Int.ceil_lt_add_one _).le
  have h2 : (log_threshold_exponent η : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right h1 hη.le
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η * (1 - η) ≤ 1 := by
    have h5 := Real.add_one_le_exp (-η)
    have h4 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h5 (Real.exp_pos η).le]
  calc Real.exp (log_threshold_exponent η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h2
    _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ 2 := by nlinarith [mul_nonneg (Real.exp_pos η).le (by linarith : (0 : ℝ) ≤ 1 - η - 9 / 10)]

theorem f_eta_is_nonneg_integer {η : ℝ} (hη : 0 < η) : (0 : ℤ) ≤ log_threshold_exponent η := by
  unfold log_threshold_exponent
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem wt_bound_by_m (a : grid_function_type) (ha : ∀ j k, a j k ≤ 1) {η : ℝ} (hη : 0 < η) (eta_le_one : η ≤ 1 / 10000) (m : ℕ) :
    grid_function_type.wt a η m 0 (log_threshold_exponent η) ≤ m := by
  calc grid_function_type.wt a η m 0 (log_threshold_exponent η) ≤ m * (Real.exp (log_threshold_exponent η * η) - 1) :=
        weight_exp_upper_bound a ha hη.le m (f_eta_is_nonneg_integer hη)
    _ ≤ m * 1 := mul_le_mul_of_nonneg_left (by linarith [exp_times_eta_le_two hη eta_le_one]) (Nat.cast_nonneg _)
    _ = m := mul_one _

theorem indicator_grid_entry_le_one (f : ℤ → ℕ) (j : ℕ) (k : ℤ) : grid_function_type.exists_J_prime_halved f j k ≤ 1 := by
  unfold grid_function_type.exists_J_prime_halved
  split_ifs <;> simp

theorem entropy_bound_with_side_e0 {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) {e₀ side : ℕ} (E : ℝ) (hh : 0 ≤ h)
    (hη : 0 < η) (eta_le_one : η ≤ 1 / 10000) (he : e₀ ≤ side) :
    total_weight_bound_gap_condition_sieve_construction h η m f (fun s => if s = 0 then e₀ else side) E ≤
      h * (Fintype.card Λ * (m + 1)) * (m * (side * Real.log 2)) + h * (Fintype.card Λ * (m + 1)) * E := by
  unfold total_weight_bound_gap_condition_sieve_construction
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by simp
  have nonvanishing_log_representation : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have log_height_bound : ∀ α : Λ × Fin (m + 1), grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) *
      (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ≤ m * (side * Real.log 2) := by
    intro α
    have hw := wt_bound_by_m (wrapped_shifted_frequency_grid m f α) (fun j k => indicator_grid_entry_le_one _ j k) hη eta_le_one m
    have hw0 := weight_nonneg_counting_estimate_sieve (wrapped_shifted_frequency_grid m f α) hη.le m 0 (log_threshold_exponent η)
    have hs : (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) ≤ side := by
      simp only
      split_ifs
      · exact_mod_cast he
      · exact le_rfl
    have hs0 : (0 : ℝ) ≤ (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) *
          (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2
        ≤ m * side * Real.log 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hw hs hs0 (Nat.cast_nonneg _)) nonvanishing_log_representation
      _ = m * (side * Real.log 2) := by ring
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => log_height_bound α
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hsum
  rw [hcard]
  have := mul_le_mul_of_nonneg_left hsum hh
  linarith
