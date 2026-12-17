module

public import Proofs.sieve_weighted_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.stepped_function_inequalities

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}

theorem existence_of_threshold_x0_stepped_function_inequalities (β₀ A a : ℝ) (K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework c : ℕ) (B C : ℝ) : ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
      2 * |C| * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ^ 2 * (((tendsto_to_zero_transverse_tendsto.K + 2 : ℕ) : ℝ) + 1) *
          Real.log R.q₀ * Real.exp (-(Real.log R.q₀ - Real.log tendsto_to_zero_transverse_tendsto.x) / 10) ≤
        1 / (3 * Real.sqrt tendsto_to_zero_transverse_tendsto.x) := by
  have key : ∀ (F E x P e n K l : ℝ), 0 ≤ F → 0 ≤ E → 1 ≤ x → 48 * F * (1 + E) ≤ x → 1 ≤ P → 0 ≤ e →
      P * e * x ^ 9 ≤ 1 → 0 ≤ n → n ≤ 2 * x → 0 ≤ K → K ≤ 4 * x * P → 0 ≤ l → l ≤ (1 + E) * x →
      F * n ^ 2 * K * l * e ≤ 1 / (3 * Real.sqrt x) := by
    intro F E x P e n K l hF hE hx hxF hP he0 he quadratic_form_real_part_nonnegativity hn hK0 hK h_last_bound_3 hl
    have hx0 : 0 ≤ x := by linarith
    have hPe : 0 ≤ P * e := mul_nonneg (by linarith) he0
    have hn2 : n ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ quadratic_form_real_part_nonnegativity hn 2
    have h1 : F * n ^ 2 * K * l * e ≤ F * (2 * x) ^ 2 * (4 * x * P) * ((1 + E) * x) * e := by
      apply mul_le_mul_of_nonneg_right _ he0
      apply mul_le_mul _ hl h_last_bound_3 (by positivity)
      apply mul_le_mul (mul_le_mul_of_nonneg_left hn2 hF) hK hK0 (by positivity)
    have hsq : Real.sqrt x ≤ x := by
      calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = x := Real.sqrt_sq hx0
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have h_sqrt_pos_2 : 0 < 3 * Real.sqrt x := by
      have : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      linarith
    refine le_trans h1 ?_
    rw [le_div_iff₀ h_sqrt_pos_2]
    calc F * (2 * x) ^ 2 * (4 * x * P) * ((1 + E) * x) * e * (3 * Real.sqrt x)
        = (48 * F * (1 + E)) * Real.sqrt x * x ^ 4 * (P * e) := by ring
      _ ≤ x * x * x ^ 4 * (P * e) := by
        apply mul_le_mul_of_nonneg_right _ hPe
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul hxF hsq hs0 hx0
      _ = x ^ 6 * (P * e) := by ring
      _ ≤ x ^ 9 * (P * e) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (by norm_num)) hPe
      _ = P * e * x ^ 9 := by ring
      _ ≤ 1 := he
  refine ⟨max 2 (48 * (2 * |C| * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2) *
    (1 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)))), ?_⟩
  intro tendsto_to_zero_transverse_tendsto R hx
  have hx2 : 2 ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_left _ _) hx
  have h_extra_31 := le_trans (le_max_right _ _) hx
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hx1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have ha := R.a_nonneg
  have h_card_mul_le : (1 : ℝ) ≤ cH := by exact_mod_cast R.c_h_lower_bound
  have height_of_finite_family_nonneg : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := Real.log_nonneg hx1
  have htx : Real.log tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hE : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) :=
    add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by linarith)
  have hq_inv : 0 < tendsto_to_zero_transverse_tendsto.x ^ a := Real.rpow_pos_of_pos hx0 a
  have hP1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x ^ a := Real.one_le_rpow hx1 ha
  have hη := tendsto_to_zero_transverse_tendsto.eta_lower_bound_2
  rw [Real.rpow_neg hx0.le] at hη
  have k_eta_bound_2 : (tendsto_to_zero_transverse_tendsto.K : ℝ) * (tendsto_to_zero_transverse_tendsto.x ^ a)⁻¹ ≤ Real.log tendsto_to_zero_transverse_tendsto.x := by
    rw [← tendsto_to_zero_transverse_tendsto.frame_K_transformation]; exact mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg _)
  have h_bound_product : (tendsto_to_zero_transverse_tendsto.K : ℝ) ≤ Real.log tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ a := by
    rwa [← div_eq_mul_inv, div_le_iff₀ hq_inv] at k_eta_bound_2
  have hK : (((tendsto_to_zero_transverse_tendsto.K + 2 : ℕ) : ℝ) + 1) ≤ 4 * tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ a := by
    push_cast
    have h1 : Real.log tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ a ≤ tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ a := mul_le_mul_of_nonneg_right htx hq_inv.le
    have h2 : tendsto_to_zero_transverse_tendsto.x ^ a ≤ tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ a := le_mul_of_one_le_left hq_inv.le hx1
    linarith
  have hn : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x := by
    rw [tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.n_eq]
    have := Nat.ceil_lt_add_one hx0.le
    linarith
  have h_q0_norm_pos : (0 : ℝ) < R.q₀ := by exact_mod_cast R.q0_prime.pos
  have h_last_bound_3 : 0 ≤ Real.log R.q₀ := Real.log_nonneg (by exact_mod_cast R.q0_prime.one_lt.le)
  have ideal_restriction_norm_bound : ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log tendsto_to_zero_transverse_tendsto.x ≤ Real.log R.q₀ := by
    rw [← Real.log_rpow hx0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) R.analytic_closure_bound
  have bound_monotone_exponent : Real.log R.q₀ ≤ Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log tendsto_to_zero_transverse_tendsto.x := by
    rw [← Real.log_rpow hx0, ← Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne']
    exact Real.log_le_log h_q0_norm_pos R.q_le_two_x
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hl : Real.log R.q₀ ≤ (1 + ((a + 12) * (cH : ℝ) + 10 * (a + 8))) * tendsto_to_zero_transverse_tendsto.x := by
    nlinarith [mul_le_mul_of_nonneg_left htx hE]
  have he : tendsto_to_zero_transverse_tendsto.x ^ a * Real.exp (-(Real.log R.q₀ - Real.log tendsto_to_zero_transverse_tendsto.x) / 10) * tendsto_to_zero_transverse_tendsto.x ^ 9 ≤ 1 := by
    have h_sub_ne_zero : tendsto_to_zero_transverse_tendsto.x ^ 9 = Real.exp (9 * Real.log tendsto_to_zero_transverse_tendsto.x) := by
      rw [show (9 : ℝ) * Real.log tendsto_to_zero_transverse_tendsto.x = ((9 : ℕ) : ℝ) * Real.log tendsto_to_zero_transverse_tendsto.x by norm_num, Real.exp_nat_mul,
        Real.exp_log hx0]
    rw [h_sub_ne_zero, Real.rpow_def_of_pos hx0, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ a + 12) (by linarith : (0 : ℝ) ≤ (cH : ℝ) - 1)) height_of_finite_family_nonneg,
      mul_nonneg ha height_of_finite_family_nonneg]
  exact key _ _ _ _ _ _ _ _ (by positivity) hE hx1 h_extra_31 hP1 (Real.exp_pos _).le he (Nat.cast_nonneg _) hn
    (by positivity) hK h_last_bound_3 hl

end spectral_character_approximation.stepped_function_inequalities
