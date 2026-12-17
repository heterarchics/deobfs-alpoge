module
public import Proofs.frequency_window_major_arc
public import Proofs.admissible_function_sieve

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression.asymptotic_power_inequalities

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

theorem predicate_monotone_in_parameters_arithmetic_log_power_inequalities {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {f : Λ → ℤ → ℕ} {e : ℕ → ℕ} {E ρ o ε lo U δ E' ρ' o' ε' U' δ' : ℝ} (hh : 0 ≤ h) (hE : E ≤ E')
    (hρ : ρ ≤ ρ') (ho : o ≤ o') (hε : ε ≤ ε') (hU : U' ≤ U) (hδ : δ ≤ δ')
    (hL : existence_of_struct_with_lwe_rounding_property w sc h η m f e E ρ o ε lo U δ) : existence_of_struct_with_lwe_rounding_property w sc h η m f e E' ρ' o' ε' lo U' δ' := by
  obtain ⟨S, hS⟩ := hL
  have hD : total_weight_bound_gap_condition_sieve_construction h η m f e E ≤ total_weight_bound_gap_condition_sieve_construction h η m f e E' := by
    unfold total_weight_bound_gap_condition_sieve_construction
    have : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * E ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * E' :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    linarith
  have hR : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ ρ' * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) :=
    mul_le_mul_of_nonneg_right hρ (Real.sqrt_nonneg _)
  obtain ⟨S', hy⟩ := approximation_data_admissible_function_sieve.mono hD hR ho hε S
  refine ⟨S', ?_⟩
  rw [hy]
  exact mono_in_U_delta hU hδ hS

theorem dominated_by_power_beyond_threshold {ϑ : ℝ} (h_threshold_pos : 0 < ϑ) (X Y : ℝ) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → X ≤ x ∧ Y ≤ x ^ ϑ := by
  refine ⟨max X (max 1 ((max Y 1) ^ ϑ⁻¹)), fun x hx => ⟨le_trans (le_max_left _ _) hx, ?_⟩⟩
  have h_r_bound_le_qy : (0 : ℝ) ≤ max Y 1 := le_trans zero_le_one (le_max_right _ _)
  have h1 : (max Y 1) ^ ϑ⁻¹ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have h0 : 0 ≤ (max Y 1) ^ ϑ⁻¹ := Real.rpow_nonneg h_r_bound_le_qy _
  calc Y ≤ max Y 1 := le_max_left _ _
    _ = ((max Y 1) ^ ϑ⁻¹) ^ ϑ := (Real.rpow_inv_rpow h_r_bound_le_qy h_threshold_pos.ne').symm
    _ ≤ x ^ ϑ := Real.rpow_le_rpow h0 h1 h_threshold_pos.le

theorem ceiling_log_bound {n : ℕ} {x_threshold : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ x_threshold) :
    1 ≤ ⌈((n : ℝ) ^ (-x_threshold))⁻¹ ^ 2⌉₊ ∧ (⌈((n : ℝ) ^ (-x_threshold))⁻¹ ^ 2⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ (2 * x_threshold) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := by linarith
  have he : ((n : ℝ) ^ (-x_threshold))⁻¹ ^ 2 = (n : ℝ) ^ (2 * x_threshold) := by
    rw [Real.rpow_neg quadratic_form_real_part_nonnegativity, inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul quadratic_form_real_part_nonnegativity]
    congr 1; push_cast; ring
  have independent_on_Z : (1 : ℝ) ≤ (n : ℝ) ^ (2 * x_threshold) := Real.one_le_rpow hn1 (by positivity)
  rw [he]
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne', ?_⟩
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ (2 * x_threshold) by linarith)
  linarith

theorem clog_two_power_bound {n P : ℕ} (hn : 2 ≤ n) (hP : 1 ≤ P) :
    (n : ℝ) ^ P ≤ 2 ^ Nat.clog 2 (n ^ P) ∧ (2 : ℝ) ^ Nat.clog 2 (n ^ P) ≤ 2 * (n : ℝ) ^ P := by
  have h1 : n ^ P ≤ 2 ^ Nat.clog 2 (n ^ P) := Nat.le_pow_clog (by norm_num) _
  have h_remaining_assumption : 1 < n ^ P := Nat.one_lt_pow (by omega) (by omega)
  have h2 : 2 ^ (Nat.clog 2 (n ^ P)).pred < n ^ P := Nat.pow_pred_clog_lt_self (by norm_num) h_remaining_assumption
  have hc : 0 < Nat.clog 2 (n ^ P) := Nat.clog_pos (by norm_num) h_remaining_assumption
  have h3 : 2 ^ Nat.clog 2 (n ^ P) ≤ 2 * n ^ P := by
    have e : 2 ^ Nat.clog 2 (n ^ P) = 2 * 2 ^ (Nat.clog 2 (n ^ P)).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hc).symm
    rw [e]
    exact Nat.mul_le_mul_left 2 h2.le
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h3

theorem floor_log_over_eta_bound {n : ℕ} {x_threshold η : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ x_threshold) (hη : 0 < η) (eta_le_one : η ≤ 1) :
    ⌊Real.log ((n : ℝ) ^ (-x_threshold)) / η⌋ ≤ 0 ∧
      Real.exp (-(((⌊Real.log ((n : ℝ) ^ (-x_threshold)) / η⌋ : ℤ) : ℝ) * η)) ≤ Real.exp 1 * (n : ℝ) ^ x_threshold := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by linarith
  have hl : Real.log ((n : ℝ) ^ (-x_threshold)) = -(x_threshold * Real.log n) := by
    rw [Real.log_rpow quadratic_form_real_part_nonnegativity]; ring
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  rw [hl]
  constructor
  · apply Int.floor_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hη.le
  · have hf := Int.lt_floor_add_one (-(x_threshold * Real.log n) / η)
    have h1 : -((⌊-(x_threshold * Real.log n) / η⌋ : ℝ) * η) < x_threshold * Real.log n + η := by
      have := mul_lt_mul_of_pos_right hf hη
      rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this
      linarith
    calc Real.exp (-((⌊-(x_threshold * Real.log n) / η⌋ : ℝ) * η)) ≤ Real.exp (x_threshold * Real.log n + 1) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1 * (n : ℝ) ^ x_threshold := by
          rw [Real.exp_add, Real.rpow_def_of_pos quadratic_form_real_part_nonnegativity, mul_comm (Real.log _) x_threshold]; ring

theorem log_product_le_pow {K C' : ℝ} {n : ℕ} (hK : 1 ≤ K) (hC' : 0 < C') (hn : 1 ≤ n) (hL : 1 ≤ Real.log n) :
    K * (C' * (n : ℝ) ^ 2 * Real.log n + n * (C' * n * Real.log n) + n) ≤
        max 6 (K * (2 * C' + 1)) * n ^ 2 * Real.log n ∧
      ((6 * n : ℕ) : ℝ) ≤ max 6 (K * (2 * C' + 1)) * n * Real.log n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : K * (2 * C' + 1) ≤ max 6 (K * (2 * C' + 1)) := le_max_right _ _
  have exponential_inverse_for_level_two : (6 : ℝ) ≤ max 6 (K * (2 * C' + 1)) := le_max_left _ _
  have h0 : 0 ≤ (n : ℝ) ^ 2 * Real.log n := mul_nonneg (by positivity) (by linarith)
  have scaled_bound_lower : (n : ℝ) ≤ n ^ 2 * Real.log n := by nlinarith
  constructor
  · calc K * (C' * (n : ℝ) ^ 2 * Real.log n + n * (C' * n * Real.log n) + n)
          = K * (2 * C') * (n ^ 2 * Real.log n) + K * n := by ring
      _ ≤ K * (2 * C') * (n ^ 2 * Real.log n) + K * (n ^ 2 * Real.log n) := by nlinarith
      _ = K * (2 * C' + 1) * (n ^ 2 * Real.log n) := by ring
      _ ≤ max 6 (K * (2 * C' + 1)) * (n ^ 2 * Real.log n) := mul_le_mul_of_nonneg_right hm1 h0
      _ = _ := by ring
  · push_cast
    have reduction_coordinate_height_dichotomy : (6 : ℝ) * n ≤ 6 * n * Real.log n := by nlinarith
    have h7 : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg (by linarith) (by linarith)
    nlinarith

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression.asymptotic_power_inequalities
