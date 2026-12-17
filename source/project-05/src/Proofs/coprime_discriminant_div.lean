module
public import Proofs.elliptic_curve_height_2

public section

namespace valuation_height_bounds_4

open WeierstrassCurve

private theorem coprime_mod_p_divisibility {A B a b : ℤ} {p : ℕ} (hp : p.Prime) (p_ge_five : 5 ≤ p)
    (hab : IsCoprime a b) (hU : (p : ℤ) ∣ duplication_map A B ![a, b] 0)
    (hV : (p : ℤ) ∣ duplication_map A B ![a, b] 1) :
    ¬ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ a ^ 3 + A * a * b ^ 2 + B * b ^ 3 ∧
      (p : ℤ) ∣ 3 * a ^ 2 + A * b ^ 2 := by
  have prime_int_p : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  simp only [duplication_map, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_id] at hU hV
  have hb : ¬ (p : ℤ) ∣ b := by
    intro hb
    have ha4 : (p : ℤ) ∣ a ^ 4 := by
      have : a ^ 4 = (a ^ 4 - 2 * A * a ^ 2 * b ^ 2 - 8 * B * a * b ^ 3 + A ^ 2 * b ^ 4) +
          b * (2 * A * a ^ 2 * b + 8 * B * a * b ^ 2 - A ^ 2 * b ^ 3) := by ring
      rw [this]
      exact dvd_add hU (dvd_mul_of_dvd_left hb _)
    exact prime_int_p.not_isUnit (hab.isUnit_of_dvd' (prime_int_p.dvd_of_dvd_pow ha4) hb)
  have hF : (p : ℤ) ∣ a ^ 3 + A * a * b ^ 2 + B * b ^ 3 := by
    rcases prime_int_p.dvd_or_dvd hV with h_tower_rewrite | hF
    · rcases prime_int_p.dvd_or_dvd h_tower_rewrite with h4 | h
      · have : p ∣ 4 := by exact_mod_cast h4
        exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
      · exact absurd h hb
    · exact hF
  refine ⟨hb, hF, prime_int_p.dvd_of_dvd_pow (n := 2) ?_⟩
  have : (3 * a ^ 2 + A * b ^ 2) ^ 2 =
      (a ^ 4 - 2 * A * a ^ 2 * b ^ 2 - 8 * B * a * b ^ 3 + A ^ 2 * b ^ 4) +
        8 * a * (a ^ 3 + A * a * b ^ 2 + B * b ^ 3) := by ring
  rw [this]
  exact dvd_add hU (dvd_mul_of_dvd_right hF _)

private theorem p_adic_rational_denominator {p : ℕ} [Fact p.Prime] {q : ℚ} {n b : ℤ}
    {k : ℕ} (hb : ¬ (p : ℤ) ∣ b) (h : q * (b : ℚ) ^ k = n) :
    padic_val_nonneg_valuation_height_bounds_5 p q ∧ ((p : ℤ) ∣ n → integral_or_positive_val p q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨by simp [padic_val_nonneg_valuation_height_bounds_5], fun _ => Or.inl rfl⟩
  have corollary_Q : b ≠ 0 := by rintro rfl; exact hb (dvd_zero _)
  have h_b_ne_zero_2 : (b : ℚ) ≠ 0 := by exact_mod_cast corollary_Q
  have complex_sign_to_zmod2 : padicValRat p q = padicValInt p n := by
    rw [← padicValRat.of_int, ← h, padicValRat.mul hq (pow_ne_zero _ h_b_ne_zero_2),
      padicValRat.pow, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hb]
    simp
  refine ⟨by rw [padic_val_nonneg_valuation_height_bounds_5, complex_sign_to_zmod2]; exact_mod_cast Nat.zero_le _, fun hn => Or.inr ?_⟩
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by
    rintro rfl
    simp [hq, h_b_ne_zero_2] at h
  rw [complex_sign_to_zmod2]
  have := (padicValInt_dvd_iff (p := p) 1 n).mp (by simpa using hn)
  rcases this with h0 | h1
  · exact absurd h0 quadratic_form_real_part_nonnegativity
  · exact_mod_cast h1

theorem no_common_factor_at_bad_prime_valuation_height_bounds_5_3 : no_common_factor_at_bad_prime_valuation_height_bounds_5_2 := by
  intro A B _ p hp p_ge_five P hP a b hab ⟨t, ht⟩ hdvd
  have := Fact.mk hp
  have hU : (p : ℤ) ∣ duplication_map A B ![a, b] 0 := hdvd.trans (Int.gcd_dvd_left _ _)
  have hV : (p : ℤ) ∣ duplication_map A B ![a, b] 1 := hdvd.trans (Int.gcd_dvd_right _ _)
  obtain ⟨hb, hF, hG⟩ := coprime_mod_p_divisibility hp p_ge_five hab hU hV
  have height_of_finite_family_nonneg := congrFun ht 0
  have height_eq_one_when_in_ring := congrFun ht 1
  cases P with
  | zero =>
    have corollary_Q : (b : ℚ) = 0 := by simpa [Affine.Point.xRep] using height_eq_one_when_in_ring
    exact hb (by rw [show b = 0 by exact_mod_cast corollary_Q]; exact dvd_zero _)
  | some x y h =>
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, mul_one] at height_of_finite_family_nonneg height_eq_one_when_in_ring
    have corollary_Q : (b : ℚ) ≠ 0 := by
      intro h0
      exact hb (by rw [show b = 0 by exact_mod_cast h0]; exact dvd_zero _)
    have hx : x * (b : ℚ) ^ 1 = a := by rw [height_of_finite_family_nonneg, height_eq_one_when_in_ring]; ring
    have hy : y ^ 2 * (b : ℚ) ^ 3 = ((a ^ 3 + A * a * b ^ 2 + B * b ^ 3 : ℤ) : ℚ) := by
      have he := (Affine.equation_iff x y).mp h.1
      simp only [weierstrass_curve_from_int] at he
      have hy2 : y ^ 2 = x ^ 3 + A * x + B := by linear_combination he
      rw [hy2]
      push_cast
      rw [← hx]
      ring
    have hg : (3 * x ^ 2 + A) * (b : ℚ) ^ 2 = ((3 * a ^ 2 + A * b ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [← hx]
      ring
    refine hP ⟨(p_adic_rational_denominator hb hx).1, ?_,
      (p_adic_rational_denominator hb hg).2 hG⟩
    rcases (p_adic_rational_denominator hb hy).2 hF with h0 | hpos
    · exact Or.inl (pow_eq_zero_iff (by norm_num) |>.mp h0)
    · refine Or.inr ?_
      rw [padicValRat.pow] at hpos
      push_cast at hpos
      omega

end valuation_height_bounds_4

end
