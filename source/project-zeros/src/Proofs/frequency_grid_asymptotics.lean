module
public import Proofs.exponential_step_inequalities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.sieve_bootstrap_existence.error_term_asymptotic_bounds
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_bootstrap_existence

def fin_sum_equiv_error_term_asymptotic_bounds (N r M' : ℕ) : (Fin N × Fin r × Fin M') ⊕ (Fin N × Fin M') ≃ (Fin N × Fin M') × Fin (r + 1) where
  toFun := Sum.elim (fun a => ((a.1, a.2.2), ⟨r - (a.2.1 : ℕ), by omega⟩)) (fun b => (b, 0))
  invFun := fun c => if hc : (c.2 : ℕ) = 0 then Sum.inr c.1
    else Sum.inl (c.1.1, ⟨r - (c.2 : ℕ), by have := c.2.2; omega⟩, c.1.2)
  left_inv := by
    rintro (⟨t, k, u⟩ | ⟨t, u⟩)
    · have hk := k.2
      have h1 : r - (k : ℕ) ≠ 0 := by omega
      have h2 : r - (r - (k : ℕ)) = k := by omega
      simp [h1, h2]
    · simp
  right_inv := by
    rintro ⟨⟨t, u⟩, s⟩
    by_cases hs : (s : ℕ) = 0
    · have h0 : s = 0 := Fin.ext hs
      subst h0
      simp
    · have := s.2
      have h2 : r - (r - (s : ℕ)) = s := by omega
      simp [hs, h2]

theorem fin_sum_equiv_inl_apply {N r M' : ℕ} (a : Fin N × Fin r × Fin M') :
    fin_sum_equiv_error_term_asymptotic_bounds N r M' (Sum.inl a) = ((a.1, a.2.2), ⟨r - (a.2.1 : ℕ), by omega⟩) := rfl

theorem inl_shift {N r M' : ℕ} (g : Fin N → ℤ → ℕ) (a : Fin N × Fin r × Fin M') :
    wrapped_shifted_frequency_grid r (fun α : Fin N × Fin M' => g α.1) (fin_sum_equiv_error_term_asymptotic_bounds N r M' (Sum.inl a)) =
      grid_function_type.exists_J_prime_halved fun k => g a.1 k - (a.2.1 : ℕ) := by
  have hk := a.2.1.2
  rw [fin_sum_equiv_inl_apply]
  unfold wrapped_shifted_frequency_grid shifted_frequency_function
  congr 1
  funext k
  show g a.1 k + (r - (a.2.1 : ℕ)) - r = g a.1 k - (a.2.1 : ℕ)
  omega

theorem inl_equals_power_two {N r M' : ℕ} (e₀ true_side_finset : ℕ) (a : Fin N × Fin r × Fin M') :
    power_of_two_from_index r (step_function_two_values e₀ true_side_finset) (fin_sum_equiv_error_term_asymptotic_bounds N r M' (Sum.inl a)) = 2 ^ true_side_finset := by
  have hk := a.2.1.2
  have h1 : r - (a.2.1 : ℕ) ≠ 0 := by omega
  rw [fin_sum_equiv_inl_apply]
  show 2 ^ (if r - (a.2.1 : ℕ) = 0 then e₀ else true_side_finset) = 2 ^ true_side_finset
  simp [h1]

theorem property_error_term_asymptotic_bounds {η : ℝ} (hη : 0 < η) {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ}
    (h_ball_bound_2 : parameter_conditions η f) (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    (wrapped_shifted_frequency_grid m f α).valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η) := by
  have hs : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
  unfold grid_function_type.valid_encoding_structure_conditional_midpoint_protocol wrapped_shifted_frequency_grid shifted_frequency_function grid_function_type.exists_J_prime_halved
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' j_eq_j_prime
    dsimp only
    by_cases h1 : j' < f α.1 k + (α.2 : ℕ) - m
    · have h2 : j < f α.1 k + (α.2 : ℕ) - m := lt_of_le_of_lt j_eq_j_prime h1
      simp [h1, h2]
    · simp [h1]
  · intro j k
    dsimp only
    split_ifs <;> simp
  · intro j k hj
    dsimp only
    have finrank_pos_3 := hf α.1 k
    have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
    simp [hn]
  · intro j k kernel_nonzero_2
    dsimp only at kernel_nonzero_2
    have hj : j < f α.1 k + (α.2 : ℕ) - m := by
      by_contra hc
      simp [hc] at kernel_nonzero_2
    have rational_in_zmultiples_implies_zero : f α.1 k ≠ 0 := by omega
    obtain ⟨transition_matrix_existence, exp_nilpotent_intertiner⟩ := h_ball_bound_2 α.1 k rational_in_zmultiples_implies_zero
    refine ⟨transition_matrix_existence, ?_⟩
    have hl := Real.log_le_log (Real.exp_pos _) exp_nilpotent_intertiner
    rw [Real.log_exp] at hl
    have hk : ((k : ℝ) + 1) ≤ Real.log 1.8 / η := by rw [le_div_iff₀ hη]; exact hl
    unfold log_threshold_exponent
    exact Int.lt_ceil.mpr (by linarith)

theorem f_eta_is_nonneg_integer {η : ℝ} (hη : 0 < η) : 0 ≤ log_threshold_exponent η := by
  unfold log_threshold_exponent
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem times_eta_le_one {η : ℝ} (hη : 0 < η) (eta_le_one : η ≤ 1 / 100) : (log_threshold_exponent η : ℝ) * η ≤ 1 := by
  unfold log_threshold_exponent
  have h1 := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have h2 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  calc (⌈Real.log 1.8 / η⌉ : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right h1.le hη.le
    _ = Real.log 1.8 + η := by field_simp
    _ ≤ 1 := by linarith

theorem wt_le_3m {η : ℝ} (hη : 0 < η) (eta_le_one : η ≤ 1 / 100) {m : ℕ} {Λ : Type} (f : Λ → ℤ → ℕ)
    (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) ≤ 3 * m := by
  have hd : ∀ k, shifted_frequency_function m f α k ≤ m := fun k => by
    unfold shifted_frequency_function
    have := hf α.1 k
    have := α.2.isLt
    omega
  have h_w_nonneg_2 := f_eta_is_nonneg_integer hη
  have h_kronecker_delta_lt_one := times_eta_le_one hη eta_le_one
  have hc : (((log_threshold_exponent η).toNat : ℕ) : ℝ) = (log_threshold_exponent η : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h_w_nonneg_2
  have hsum := exponential_step_nonnegativity.sum_counts_equals_e η (log_threshold_exponent η).toNat
  rw [Int.toNat_of_nonneg h_w_nonneg_2, hc] at hsum
  have he : Real.exp ((log_threshold_exponent η : ℝ) * η) ≤ 3 :=
    (Real.exp_le_exp.mpr h_kronecker_delta_lt_one).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  unfold wrapped_shifted_frequency_grid
  rw [exponential_step_nonnegativity.wt_eq_sum_exp_steps _ η m 0 (log_threshold_exponent η) hd]
  calc ∑ k ∈ Finset.Ico 0 (log_threshold_exponent η), (shifted_frequency_function m f α k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))
      ≤ ∑ k ∈ Finset.Ico 0 (log_threshold_exponent η), (m : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hd k) (exponential_step_nonnegativity.approximation_bound_nonneg hη.le k)
    _ = m * (Real.exp ((log_threshold_exponent η : ℝ) * η) - 1) := by rw [← Finset.mul_sum, hsum]
    _ ≤ 3 * m := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        nlinarith

theorem entropy_bound_with_side_e0 {h η : ℝ} (hh : 0 ≤ h) (hη : 0 < η) (eta_le_one : η ≤ 1 / 100) {m : ℕ} {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (hf : ∀ ℓ k, f ℓ k ≤ m) (e : ℕ → ℕ) (E L : ℝ) (hL : ∀ s, (e s : ℝ) * Real.log 2 ≤ L) :
    total_weight_bound_gap_condition_sieve_construction h η m f e E ≤ h * (Fintype.card (Λ × Fin (m + 1)) * (3 * m * L + E)) := by
  unfold total_weight_bound_gap_condition_sieve_construction
  have linear_le_tower : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have l_pos : 0 ≤ L := le_trans (mul_nonneg (Nat.cast_nonneg _) linear_le_tower) (hL 0)
  have log_height_bound : ∀ α : Λ × Fin (m + 1), grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) * e α.2 * Real.log 2 ≤ 3 * m * L := by
    intro α
    have h1 := wt_le_3m hη eta_le_one f hf α
    have h3 : 0 ≤ (e α.2 : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) linear_le_tower
    calc grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) * e α.2 * Real.log 2
        = grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) * ((e α.2 : ℝ) * Real.log 2) := by ring
      _ ≤ (3 * m) * L := mul_le_mul h1 (hL _) h3 (by positivity)
  have hsum : ∑ α : Λ × Fin (m + 1), grid_function_type.wt (wrapped_shifted_frequency_grid m f α) η m 0 (log_threshold_exponent η) * e α.2 * Real.log 2 ≤
      (Fintype.card (Λ × Fin (m + 1)) : ℝ) * (3 * m * L) := by
    calc _ ≤ ∑ _α : Λ × Fin (m + 1), 3 * (m : ℝ) * L := Finset.sum_le_sum fun α _ => log_height_bound α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left hsum hh
  linarith

end spectral_character_approximation.sieve_bootstrap_existence.error_term_asymptotic_bounds
