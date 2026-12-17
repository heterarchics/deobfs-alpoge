module
public import Proofs.weierstrass_sequence_bounds

public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds Real

private lemma divisor_count_from_factorization (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (n.factorization p + 1) = n.divisors.card :=
  (Nat.card_divisors hn).symm

private lemma power_bound_inequality_valuation_height_bounds_5_2 {C N : ℝ} (hC : 1 ≤ C) (hN : 0 ≤ N) (m : ℕ) :
    (C * N ^ (7 : ℝ)) ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) ≤ C * N ^ (1 / ((m : ℝ) + 1)) := by
  have hk : (0 : ℝ) < ((7 * m + 7 : ℕ) : ℝ) := by positivity
  have field_extension_transfer : 0 ≤ N ^ (7 : ℝ) := rpow_nonneg hN _
  rw [mul_rpow (by linarith) field_extension_transfer, ← rpow_mul hN]
  have he : (7 : ℝ) * (1 / ((7 * m + 7 : ℕ) : ℝ)) = 1 / ((m : ℝ) + 1) := by
    push_cast
    field_simp
  rw [he]
  gcongr
  calc C ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) ≤ C ^ (1 : ℝ) := by
        apply rpow_le_rpow_of_exponent_le hC
        rw [div_le_one hk]
        exact_mod_cast (by omega : 1 ≤ 7 * m + 7)
    _ = C := rpow_one C

theorem divisor_bound_implies_conclusion : divisor_bound_hypothesis_imply_conclusion_prop := by
  intro hD symplectic_faithful K hK m W hΔ exists_orthogonal_nilpotent_element
  set D := W.Δ.natAbs with hd_def
  have hD0 : D ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  rw [divisor_count_from_factorization D hD0]
  set N : ℝ := (curve_radical_bound W : ℝ) with card_def_2
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set G : ℝ := (explicit_septic_bound_K K 0 : ℝ) with h_zero
  have hG : 1 ≤ G := by
    simp only [h_zero, explicit_septic_bound_K]
    have : 1 ≤ 6 ^ 12 * 36 ^ 7 * max (K (linear_formula_36m40 0)) 1 ^ 7 :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have h_intro_115 := symplectic_faithful K hK 0 W hΔ exists_orthogonal_nilpotent_element
  have h7 : (6 : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1) = 7 := by norm_num
  rw [h7] at h_intro_115
  have h_obtain_mid : (D : ℝ) ≤ G * N ^ (7 : ℝ) := by
    refine le_trans ?_ h_intro_115
    have habs : (D : ℝ) = ((|W.Δ| : ℤ) : ℝ) := by
      rw [hd_def, Nat.cast_natAbs]
    rw [habs]
    exact_mod_cast le_max_right _ _
  have hcard := hD (7 * m + 7) D (by omega)
  have bounded_integral_power_and_root : (D : ℝ) ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) ≤ G * N ^ (1 / ((m : ℝ) + 1)) :=
    le_trans (rpow_le_rpow (Nat.cast_nonneg _) h_obtain_mid (by positivity))
      (power_bound_inequality_valuation_height_bounds_5_2 hG hN m)
  have hconst : (exponential_bound_K K m : ℝ) =
      ((2 * (7 * m + 7)) ^ 2 ^ (7 * m + 7) : ℕ) * G := by
    simp only [exponential_bound_K, h_zero]
    rw [show 14 * m + 14 = 2 * (7 * m + 7) by ring]
    push_cast
    ring
  rw [hconst, mul_assoc]
  calc (D.divisors.card : ℝ)
      ≤ ((2 * (7 * m + 7)) ^ 2 ^ (7 * m + 7) : ℕ) * (D : ℝ) ^ (1 / ((7 * m + 7 : ℕ) : ℝ)) :=
        hcard
    _ ≤ ((2 * (7 * m + 7)) ^ 2 ^ (7 * m + 7) : ℕ) * (G * N ^ (1 / ((m : ℝ) + 1))) := by
        gcongr

end valuation_height_bounds_3
