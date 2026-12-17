module

public import Proofs.torsion_height_diophantine

@[expose] public section

namespace valuation_height_bounds_4.diophantine_approximation_and_torsion

open diophantine_approximation_height_bounds NumberField Real Module WeierstrassCurve

private lemma rat_num_den_of_coprime_int {a b : ℤ} (hb : b ≠ 0) (hab : IsCoprime a b) :
    ((a : ℚ) / b).num.natAbs = a.natAbs ∧ ((a : ℚ) / b).den = b.natAbs := by
  have hcop : Nat.Coprime (b.sign * a).natAbs |b|.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hb, one_mul, Int.natAbs_abs]
    exact Int.isCoprime_iff_gcd_eq_one.mp hab
  have heq : (a : ℚ) / b = ((b.sign * a : ℤ) : ℚ) / ((|b| : ℤ) : ℚ) := by
    rcases hb.lt_or_gt with h | h
    · rw [Int.sign_eq_neg_one_of_neg h, abs_of_neg h]
      push_cast
      rw [neg_one_mul, neg_div_neg_eq]
    · rw [Int.sign_eq_one_of_pos h, abs_of_pos h, one_mul]
  have hpos : 0 < |b| := abs_pos.mpr hb
  rw [heq, Rat.num_div_eq_of_coprime hpos hcop]
  refine ⟨by rw [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hb, one_mul], ?_⟩
  have := Rat.den_div_eq_of_coprime hpos hcop
  rw [← Int.natAbs_abs b]
  omega

private lemma j_invariant_formula_diophantine_approximation_and_torsion (W : WeierstrassCurve ℤ) :
    j_invariant_variant (W.baseChange ℚ) = ((W.c₄ ^ 3 : ℤ) : ℚ) / (W.Δ : ℚ) := by
  simp [j_invariant_variant, baseChange, map_c₄, map_Δ]

private lemma ht_weierstrass_log_formula {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0)
    (hcop : IsCoprime W.Δ W.c₄) :
    ht (j_invariant_variant (W.baseChange ℚ)) = log (max (W.c₄.natAbs ^ 3) W.Δ.natAbs : ℕ) := by
  obtain ⟨hnum, hden⟩ := rat_num_den_of_coprime_int hΔ hcop.symm.pow_left
  rw [ht, Rat.logHeight₁_eq_log_max, finrank_self, Nat.cast_one, div_one, j_invariant_formula_diophantine_approximation_and_torsion, hnum,
    hden, Int.natAbs_pow]

theorem coprime_vanishing_implies_exponential_bound_unconditional : coprime_vanishing_implies_exponential_bound := by
  intro h_semiconj_of_real B hB W p hΔ hcop hp h_extra_31 h_j_bound_2
  have base_change_delta_ne : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have h_approx_bound_10 := hB ℚ (W.baseChange ℚ) p base_change_delta_ne hp h_extra_31 h_j_bound_2
  rw [h_semiconj_of_real W hΔ hcop, finrank_self, discr_rat, ht_weierstrass_log_formula hΔ hcop] at h_approx_bound_10
  simp only [mul_zero, zero_add, Int.cast_one, abs_one, log_one, add_zero, mul_one] at h_approx_bound_10
  set M := max (W.c₄.natAbs ^ 3) W.Δ.natAbs
  have hM : 0 < (M : ℝ) := by exact_mod_cast (Int.natAbs_pos.mpr hΔ).trans_le (le_max_right _ _)
  have hle : (M : ℝ) ≤ 3 ^ B 1 := by
    calc (M : ℝ) ≤ exp (B 1) := (log_le_iff_le_exp hM).mp h_approx_bound_10
      _ = exp 1 ^ B 1 := by rw [← exp_nat_mul, mul_one]
      _ ≤ 3 ^ B 1 := by gcongr; exact exp_one_lt_three.le
  have hle' : M ≤ 3 ^ B 1 := by exact_mod_cast hle
  exact ⟨(le_max_left _ _).trans hle', (le_max_right _ _).trans hle'⟩

end valuation_height_bounds_4.diophantine_approximation_and_torsion
