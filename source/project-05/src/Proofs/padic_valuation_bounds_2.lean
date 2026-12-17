module
public import Proofs.weierstrass_reduction_torsion

public section

namespace valuation_height_bounds_4

open WithZero

variable {p : ℕ} [Fact p.Prime]

private lemma padic_valuation_eq_exp_neg_padicValRat {x : ℚ} (hx : x ≠ 0) :
    Rat.padicValuation p x = exp (-padicValRat p x) := by
  simp [Rat.padicValuation, hx]

private lemma padic_valuation_le_one_iff_nonneg (x : ℚ) :
    Rat.padicValuation p x ≤ 1 ↔ padic_val_nonneg_valuation_height_bounds_5 p x := by
  unfold padic_val_nonneg_valuation_height_bounds_5
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [padic_valuation_eq_exp_neg_padicValRat hx, ← exp_zero, exp_le_exp]
    omega

private lemma padic_valuation_lt_one_iff_integral_or_positive (x : ℚ) :
    Rat.padicValuation p x < 1 ↔ integral_or_positive_val p x := by
  unfold integral_or_positive_val
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [padic_valuation_eq_exp_neg_padicValRat hx, ← exp_zero, exp_lt_exp]
    simp only [hx, false_or]
    omega

private lemma padic_valuation_int_eq_exp {m : ℤ} (hm : m ≠ 0) :
    Rat.padicValuation p (m : ℚ) = exp (-(padicValInt p m : ℤ)) := by
  rw [padic_valuation_eq_exp_neg_padicValRat (by exact_mod_cast hm), padicValRat.of_int]

private lemma padic_valuation_le_exp_iff_dvd (m : ℤ) (k : ℕ) :
    Rat.padicValuation p (m : ℚ) ≤ exp (-(k : ℤ)) ↔ (p : ℤ) ^ k ∣ m := by
  rw [padicValInt_dvd_iff]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [padic_valuation_int_eq_exp hm, exp_le_exp]
    simp only [hm, false_or]
    omega

private lemma padic_valuation_int_le_one (m : ℤ) : Rat.padicValuation p (m : ℚ) ≤ 1 := by
  rw [Rat.padicValuation_cast]
  exact Int.padicValuation_le_one p m

private lemma padic_valuation_int_lt_one_iff_dvd (m : ℤ) :
    Rat.padicValuation p (m : ℚ) < 1 ↔ (p : ℤ) ∣ m := by
  rw [Rat.padicValuation_cast, Int.padicValuation_lt_one_iff]

private lemma padic_valuation_int_eq_one_of_not_dvd {m : ℤ} (h : ¬ (p : ℤ) ∣ m) :
    Rat.padicValuation p (m : ℚ) = 1 := by
  rw [Rat.padicValuation_cast, Int.padicValuation_eq_one_iff]
  exact h

private lemma padic_valuation_two_eq_one (p_ge_five : 5 ≤ p) : Rat.padicValuation p 2 = 1 := by
  have h2 : (2 : ℚ) = ((2 : ℤ) : ℚ) := by norm_num
  rw [h2]
  refine padic_valuation_int_eq_one_of_not_dvd fun h => ?_
  have := Int.le_of_dvd (by norm_num) h
  omega

private lemma padic_valuation_three_eq_one (p_ge_five : 5 ≤ p) : Rat.padicValuation p 3 = 1 := by
  have h3 : (3 : ℚ) = ((3 : ℤ) : ℚ) := by norm_num
  rw [h3]
  refine padic_valuation_int_eq_one_of_not_dvd fun h => ?_
  have := Int.le_of_dvd (by norm_num) h
  omega

private lemma predicate_equiv_padic_valuation {A B : ℤ} (P : elliptic_curve_points_type A B) :
    bad_reduction_at_p p P ↔
      reduction_type_point_condition (Rat.padicValuation p) (A := (A : ℚ)) (B := (B : ℚ)) P := by
  cases P with
  | zero => exact Iff.rfl
  | some x y h =>
    show padic_val_nonneg_valuation_height_bounds_5 p x ∧ integral_or_positive_val p y ∧ integral_or_positive_val p (3 * x ^ 2 + A) ↔
      Rat.padicValuation p x ≤ 1 ∧ Rat.padicValuation p y < 1 ∧
        Rat.padicValuation p (3 * x ^ 2 + A) < 1
    rw [padic_valuation_le_one_iff_nonneg, padic_valuation_lt_one_iff_integral_or_positive,
      padic_valuation_lt_one_iff_integral_or_positive]

private lemma dvd_B_from_dvd_discriminant_and_A {A B : ℤ} (p_ge_five : 5 ≤ p) (h_dvd_discr : (p : ℤ) ∣ elliptic_curve_discriminant A B)
    (h_24 : (p : ℤ) ∣ A) : (p : ℤ) ∣ B := by
  have prime_int_p : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have h := dvd_sub h_dvd_discr (dvd_mul_of_dvd_right (dvd_pow h_24 three_ne_zero) 4)
  rw [show elliptic_curve_discriminant A B - 4 * A ^ 3 = 3 ^ 3 * B ^ 2 by unfold elliptic_curve_discriminant; ring] at h
  rcases prime_int_p.dvd_or_dvd h with h | h
  · have := Int.le_of_dvd (by norm_num) (prime_int_p.dvd_of_dvd_pow h)
    omega
  · exact prime_int_p.dvd_of_dvd_pow h

theorem main_theorem_16 : good_reduction_main_conclusion := by
  intro h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro A B _ p hp p_ge_five P Q hP hQ
    have : Fact p.Prime := ⟨hp⟩
    rw [predicate_equiv_padic_valuation] at hP hQ ⊢
    exact h0 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (padic_valuation_two_eq_one p_ge_five)
      (padic_valuation_three_eq_one p_ge_five) (padic_valuation_int_le_one A)
      (padic_valuation_int_le_one B) P Q hP hQ
  · intro A B hD p hp p_ge_five _ h_24 P
    have : Fact p.Prime := ⟨hp⟩
    rw [predicate_equiv_padic_valuation]
    refine h1 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (padic_valuation_two_eq_one p_ge_five)
      (padic_valuation_three_eq_one p_ge_five) (padic_valuation_int_eq_one_of_not_dvd h_24)
      (padic_valuation_int_le_one B) (padicValInt p (elliptic_curve_discriminant A B)) ?_ P
    have hcast : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = ((elliptic_curve_discriminant A B : ℤ) : ℚ) := by
      simp [elliptic_curve_discriminant]
    rw [hcast, padic_valuation_int_eq_exp hD]
  · intro A B _ p hp p_ge_five h_dvd_discr h_24 h_main_bound_2 P
    have : Fact p.Prime := ⟨hp⟩
    rw [predicate_equiv_padic_valuation]
    refine h2 ℚ (Rat.padicValuation p) (A : ℚ) (B : ℚ) (padic_valuation_two_eq_one p_ge_five)
      (padic_valuation_three_eq_one p_ge_five) ((padic_valuation_int_lt_one_iff_dvd A).2 h_24)
      ((padic_valuation_int_lt_one_iff_dvd B).2 (dvd_B_from_dvd_discriminant_and_A p_ge_five h_dvd_discr h_24)) ?_ P
    rintro ⟨homogeneous_ideal_mem, h_dual_bound⟩
    exact h_main_bound_2 ⟨(padic_valuation_le_exp_iff_dvd A 4).1 homogeneous_ideal_mem,
      (padic_valuation_le_exp_iff_dvd B 6).1 h_dual_bound⟩

end valuation_height_bounds_4
