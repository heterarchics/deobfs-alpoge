module
public import Proofs.weierstrass_sequence_bounds

@[expose] public section

namespace valuation_height_bounds_4

private lemma abs_int_le_pow (z : ℤ) {n : ℕ} (hn : n ≠ 0) : |z| ≤ |z| ^ n := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [hn]
  · exact le_self_pow₀ (Int.one_le_abs hz) hn

private lemma real_pow_seven_eq (x : ℝ) :
    x ^ (6 + 1 / (((0 : ℕ) : ℝ) + 1)) = x ^ (7 : ℕ) := by
  rw [← Real.rpow_natCast]
  norm_num

private lemma weierstrass_coefficient_bound (K : ℕ → ℕ) (symplectic_faithful : weierstrass_max_coefficient_bound_valuation_height_bounds_5 (explicit_septic_bound_K K))
    {X : ℕ} {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (exists_orthogonal_nilpotent_element : minimal_discriminant W)
    (hX : curve_radical_bound W ≤ X) :
    max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| ≤ (scaled_septic_bound_K K X : ℤ) := by
  have h := symplectic_faithful 0 W hΔ exists_orthogonal_nilpotent_element
  rw [real_pow_seven_eq] at h
  have hN : (curve_radical_bound W : ℝ) ^ 7 ≤ (X : ℝ) ^ 7 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hX) 7
  have h' : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤
      ((scaled_septic_bound_K K X : ℕ) : ℝ) := by
    rw [scaled_septic_bound_K, Nat.cast_mul, Nat.cast_pow]
    exact h.trans (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _))
  exact_mod_cast h'

theorem single_hypothesis_implies_conjunction : single_hypothesis_yields_conjunction := by
  intro symplectic_faithful
  refine ⟨fun K hK m W hΔ exists_orthogonal_nilpotent_element => ?_, fun K hK X W hΔ exists_orthogonal_nilpotent_element hX => ?_⟩
  · refine le_trans ?_ (symplectic_faithful K hK m W hΔ exists_orthogonal_nilpotent_element)
    rw [← Int.cast_abs]
    exact_mod_cast le_max_right _ _
  · have hB := weierstrass_coefficient_bound K (symplectic_faithful K hK) hΔ exists_orthogonal_nilpotent_element hX
    refine ⟨?_, ?_, ?_⟩ <;> apply (Nat.cast_le (α := ℤ)).mp <;> rw [Int.natCast_natAbs]
    · exact (abs_int_le_pow W.c₄ three_ne_zero).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans hB))
    · refine (abs_int_le_pow W.c₆ two_ne_zero).trans ?_
      rw [sq_abs]
      exact (le_max_right _ _).trans ((le_max_left _ _).trans hB)
    · exact (le_max_right _ _).trans hB

end valuation_height_bounds_4
