module
public import Proofs.p_adic_lattice_points

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds

open diophantine_approximation_height_bounds Real Module MvPolynomial

namespace coefficient_sum_log_monotonicity

private theorem sum_abs_coeff_equals_poly_coefficient_sum {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ m ∈ P.support, |(P.coeff m : ℝ)| = (poly_coefficient_sum P : ℝ) := by
  simp [poly_coefficient_sum, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]

private theorem log_monotone_natural {n : ℕ} {B : ℝ} (hB : 1 ≤ B) (hn : (n : ℝ) ≤ B) :
    Real.log n ≤ Real.log B := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa using Real.log_nonneg hB
  · exact Real.log_le_log (by exact_mod_cast hpos) hn

private theorem period_pair_element_classification {p : ℕ} (Λ : PeriodPair) (i : p_adic_index_type p) :
    period_pair_eval Λ i = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
      period_pair_eval Λ i = Λ.weierstrassP (sum_of_two_lattice_shifts Λ h a) ∨
        period_pair_eval Λ i = Λ.derivWeierstrassP (sum_of_two_lattice_shifts Λ h a) := by
  rcases i with _ | ⟨_ | _, h, a⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h, a, Or.inl rfl⟩
  · exact Or.inr ⟨h, a, Or.inr rfl⟩

end coefficient_sum_log_monotonicity

open coefficient_sum_log_monotonicity in
theorem composite_prop_b_instance : coefficient_sum_log_monotonicity := by
  intro derivation_bound h_intro_param_4 h_intro_60 h_size_param h_good_element h_root_intro p _ L _ j Λ A N T S b a k hp h_main_bound h_extra_58 hN hT hS hb ha hk
  choose Q hQ using derivation_bound
  have h_sum_eq_8 := h_intro_60 p Λ Q N S b a k hp (fun r z hz => (hQ r).2.2 Λ z hz)
  obtain ⟨γ, hγ⟩ := h_good_element p L j Λ A Q N S b a k h_extra_58 hS
  rw [h_sum_eq_8, ← hγ]
  by_cases h_diag_bound : γ = 0
  · left
    simp [h_diag_bound]
  right
  set l := loc_scale (finrank ℚ L) (ht j) p with hl
  have ideal_restriction_norm_bound := (h_intro_param_4 p L j Λ A l hp h_main_bound h_extra_58 rfl).2.2 (p_adic_index_type p) (composed_polynomial Q S b a k)
    (period_pair_eval Λ) γ (period_pair_element_classification Λ) hγ h_diag_bound
  obtain ⟨total_coeff_degree, hlen⟩ := h_size_param p Q N T S b a k (fun r => ⟨(hQ r).1, (hQ r).2.1⟩) hN hb ha hk
  have analytic_approx : 1 ≤ T := by omega
  have h_approx_bound_12 : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hnum := h_root_intro (finrank ℚ L) p T (ht j) (by omega) analytic_approx hT h_approx_bound_12
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have h_last_bound_2 : 0 ≤ l := by
    have := Real.log_nonneg hp1
    simp only [hl, loc_scale]
    positivity
  have hB : (1 : ℝ) ≤ 7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T := by
    have not_in_t1 : (1 : ℝ) ≤ T := by exact_mod_cast analytic_approx
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ 10 := one_le_pow₀ hp1
    have h2 : (1 : ℝ) ≤ (14 * (T : ℝ) ^ 2) ^ T := one_le_pow₀ (by nlinarith)
    nlinarith
  have nonvanishing_log_representation : Real.log (∑ m ∈ (composed_polynomial Q S b a k).support,
      |((composed_polynomial Q S b a k).coeff m : ℝ)|) ≤ Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) := by
    rw [sum_abs_coeff_equals_poly_coefficient_sum]
    exact log_monotone_natural hB (by exact_mod_cast hlen)
  have h_deriv_degree_le : ((composed_polynomial Q S b a k).totalDegree : ℝ) ≤ T + 3 := by exact_mod_cast total_coeff_degree
  have hsum : (finrank ℚ L : ℝ) * Real.log (∑ m ∈ (composed_polynomial Q S b a k).support,
      |((composed_polynomial Q S b a k).coeff m : ℝ)|) + l / 10 * (composed_polynomial Q S b a k).totalDegree ≤
      l ^ 2 * T / 10 := by
    have h1 := mul_le_mul_of_nonneg_left nonvanishing_log_representation (Nat.cast_nonneg (finrank ℚ L) : (0 : ℝ) ≤ finrank ℚ L)
    have h2 := mul_le_mul_of_nonneg_left h_deriv_degree_le (by positivity : (0 : ℝ) ≤ l / 10)
    linarith
  have hpos : 0 < ‖((γ : hypothesis_bundle_discriminant_height_main) : ℂ)‖ := by
    rw [norm_pos_iff]
    exact_mod_cast h_diag_bound
  calc Real.exp (-(l ^ 2 * T / 10)) ≤ Real.exp (Real.log ‖((γ : hypothesis_bundle_discriminant_height_main) : ℂ)‖) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = ‖((γ : hypothesis_bundle_discriminant_height_main) : ℂ)‖ := Real.exp_log hpos

end valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds
