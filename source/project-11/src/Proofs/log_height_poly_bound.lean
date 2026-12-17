import Proofs.diophantine_elimination

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.rational_height_bounds_2
open bounded_height_framework bounded_height_framework.V MvPolynomial Height
open Fintype (card)

theorem log_height_bound_rational_rational_height_bounds_2 {q : ℚ} {N : ℤ} {M : ℕ} (hM : 0 < M) (h : q * M = N) :
    logHeight₁ q ≤ Real.log (max N.natAbs M : ℕ) := by
  rw [Rat.logHeight₁_eq_log_max]
  have h1 : (q.num : ℚ) * M = N * q.den := by rw [← Rat.mul_den_eq_num, ← h]; ring
  have h2 : q.num * (M : ℤ) = N * (q.den : ℤ) := by exact_mod_cast h1
  have hab : q.num.natAbs * M = N.natAbs * q.den := by
    have := congrArg Int.natAbs h2
    simpa [Int.natAbs_mul] using this
  have hden : q.den ≤ M :=
    Nat.le_of_dvd hM (q.reduced.symm.dvd_of_dvd_mul_left (by rw [hab]; exact dvd_mul_left _ _))
  have hnum : q.num.natAbs ≤ N.natAbs := by
    rcases Nat.eq_zero_or_pos N.natAbs with h0 | h0
    · rw [h0, zero_mul, Nat.mul_eq_zero] at hab
      rcases hab with hab | hab
      · rw [hab, h0]
      · omega
    · exact Nat.le_of_dvd h0 (q.reduced.dvd_of_dvd_mul_right
          (by rw [← hab]; exact dvd_mul_right _ _))
  have hpos : (0 : ℝ) < (max q.num.natAbs q.den : ℕ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le q.pos (le_max_right _ _))
  exact Real.log_le_log hpos (Nat.cast_le.mpr (max_le_max hnum hden))

theorem rational_power_denominator_simplify {q : ℚ} {a c : ℕ} (h : a ≤ c) :
    q ^ a * (q.den : ℚ) ^ c = (q.num : ℚ) ^ a * (q.den : ℚ) ^ (c - a) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow, Rat.mul_den_eq_num]

theorem num_den_power_abs_bound {q : ℚ} {a c : ℕ} (h : a ≤ c) :
    |q.num ^ a * (q.den : ℤ) ^ (c - a)| ≤ ((max q.num.natAbs q.den : ℕ) : ℤ) ^ c := by
  have h1 : |q.num| ≤ ((max q.num.natAbs q.den : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_left _ _
  have h2 : (q.den : ℤ) ≤ ((max q.num.natAbs q.den : ℕ) : ℤ) := by exact_mod_cast le_max_right _ _
  rw [abs_mul, abs_pow, abs_pow, Nat.abs_cast]
  calc |q.num| ^ a * (q.den : ℤ) ^ (c - a)
      ≤ ((max q.num.natAbs q.den : ℕ) : ℤ) ^ a * ((max q.num.natAbs q.den : ℕ) : ℤ) ^ (c - a) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 a) (pow_le_pow_left₀ (by positivity) h2 _)
          (by positivity) (by positivity)
    _ = ((max q.num.natAbs q.den : ℕ) : ℤ) ^ c := by rw [← pow_add, Nat.add_sub_cancel' h]

theorem logHeight_bound_aeval {c : ℕ} {ι : Type} [Fintype ι] (y : ι → ℚ) (P : MvPolynomial ι ℤ)
    (hP : bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent c P) :
    logHeight₁ (aeval y P) ≤ c * Real.log 2 + c * ∑ l, logHeight₁ (y l) := by
  classical
  have total_coeff_degree : ∀ m ∈ P.support, ∀ l, m l ≤ c := fun m hm l =>
    (monomial_le_degreeOf l hm).trans ((degreeOf_le_totalDegree P l).trans hP.1)
  have h_h_pos : ∀ l, 0 < max (y l).num.natAbs (y l).den :=
      fun l => lt_of_lt_of_le (y l).pos (le_max_right _ _)
  have heq : aeval y P * ((∏ l, (y l).den ^ c : ℕ) : ℚ) =
      ((∑ m ∈ P.support, P.coeff m * ∏ l, (y l).num ^ m l * ((y l).den : ℤ) ^ (c - m l) : ℤ) :
          ℚ) := by
    rw [aeval_def, eval₂_eq', Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [algebraMap_int_eq, Int.coe_castRingHom, mul_assoc, ← Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun l _ => rational_power_denominator_simplify (total_coeff_degree m hm l))
  have hsum : ∑ m ∈ P.support, |P.coeff m| ≤ 2 ^ c := by
    have h := (Nat.cast_le (α := ℤ)).mpr hP.2
    push_cast [← Int.abs_eq_natAbs] at h
    exact h
  have hN : |∑ m ∈ P.support, P.coeff m * ∏ l, (y l).num ^ m l * ((y l).den : ℤ) ^ (c - m l)| ≤
      2 ^ c * ((∏ l, max (y l).num.natAbs (y l).den ^ c : ℕ) : ℤ) := by
    calc _ ≤ ∑ m ∈ P.support, |P.coeff m * ∏ l, (y l).num ^ m l * ((y l).den : ℤ) ^ (c - m l)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ P.support, |P.coeff m| * ((∏ l, max (y l).num.natAbs (y l).den ^ c : ℕ) : ℤ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [abs_mul, Finset.abs_prod, Nat.cast_prod]
          simp only [Nat.cast_pow]
          exact mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun l _ => abs_nonneg _) fun l _ =>
                num_den_power_abs_bound (total_coeff_degree m hm l))
            (abs_nonneg _)
      _ = (∑ m ∈ P.support, |P.coeff m|) * ((∏ l, max (y l).num.natAbs (y l).den ^ c : ℕ) : ℤ) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by positivity)
  have sum_support_prod : (∑ m ∈ P.support, P.coeff m * ∏ l,
      (y l).num ^ m l * ((y l).den : ℤ) ^ (c - m l)).natAbs ≤ 2 ^ c * ∏ l,
          max (y l).num.natAbs (y l).den ^ c := by
    have : ((∑ m ∈ P.support, P.coeff m * ∏ l,
        (y l).num ^ m l * ((y l).den : ℤ) ^ (c - m l)).natAbs : ℤ) ≤
            ((2 ^ c * ∏ l, max (y l).num.natAbs (y l).den ^ c : ℕ) : ℤ) := by
      rw [← Int.abs_eq_natAbs]; exact_mod_cast hN
    exact_mod_cast this
  have hM : ∏ l, (y l).den ^ c ≤ 2 ^ c * ∏ l, max (y l).num.natAbs (y l).den ^ c :=
    (Finset.prod_le_prod fun l _ => Nat.pow_le_pow_left (le_max_right _ _) c).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos c))
  have m_pos_x : 0 < ∏ l, (y l).den ^ c := Finset.prod_pos fun l _ => pow_pos (y l).pos c
  have hle := (log_height_bound_rational_rational_height_bounds_2 m_pos_x heq).trans
    (Real.log_le_log (Nat.cast_pos.mpr (lt_of_lt_of_le m_pos_x (le_max_right _ _)))
        (Nat.cast_le.mpr (max_le sum_support_prod hM)))
  have nonvanishing_log_representation : Real.log ((2 ^ c * ∏ l, max (y l).num.natAbs (y l).den ^ c : ℕ) : ℝ) =
      c * Real.log 2 + c * ∑ l, logHeight₁ (y l) := by
    push_cast
    rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr
        fun l _ => by have := h_h_pos l; positivity),
      Real.log_pow, Real.log_prod (fun l _ => by have := h_h_pos l; positivity), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Real.log_pow, Rat.logHeight₁_eq_log_max]
    push_cast
    rfl
  exact hle.trans nonvanishing_log_representation.le

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.rational_height_bounds_2

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
open bounded_height_framework bounded_height_framework.V
open Fintype (card)

theorem log_height_bound_for_polynomial_evaluation_variable_elimination_step_group : rational_height_bounds_2 := by
  intro c ι _ y P h hP hy
  refine (rational_height_bounds_2.logHeight_bound_aeval y P hP).trans ?_
  have hsum : ∑ l, Height.logHeight₁ (y l) ≤ card ι * h := by
    simpa [Finset.card_univ, nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ _ h
        fun l _ => hy l
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left hsum hc, mul_le_mul_of_nonneg_left h2 hc]

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
