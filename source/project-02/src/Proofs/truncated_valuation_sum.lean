import Mathlib

noncomputable section

open PowerSeries Finset

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.truncated_valuation_estimates

variable {R : Type} [CommRing R] (ν : RingSeminorm R) {r : ℝ}

def truncated_valuation_weighted_sum (r : ℝ) (N : ℕ) (q : PowerSeries R) : ℝ :=
  ∑ k ∈ range (N + 1), ν (coeff k q) * r ^ k

private theorem valuation_finite_sum_leq {ι : Type} (s : Finset ι) (f : ι → R) : ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (map_add_le_add ν _ _).trans (add_le_add le_rfl ih)

theorem truncated_valuation_sum_nonneg (hr : 0 ≤ r) (N : ℕ) (q : PowerSeries R) : 0 ≤ truncated_valuation_weighted_sum ν r N q :=
  sum_nonneg fun k _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k)

theorem single_coeff_leq_truncated_sum (hr : 0 ≤ r) {N k : ℕ} (hk : k ≤ N) (q : PowerSeries R) :
    ν (coeff k q) * r ^ k ≤ truncated_valuation_weighted_sum ν r N q :=
  single_le_sum (f := fun k => ν (coeff k q) * r ^ k) (fun k _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k))
    (mem_range.mpr (by omega))

theorem truncated_sum_monotone_in_N (hr : 0 ≤ r) {N N' : ℕ} (h : N ≤ N') (q : PowerSeries R) :
    truncated_valuation_weighted_sum ν r N q ≤ truncated_valuation_weighted_sum ν r N' q :=
  sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
    fun k _ _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k)

theorem truncated_sum_subadditive (hr : 0 ≤ r) (N : ℕ) (p q : PowerSeries R) :
    truncated_valuation_weighted_sum ν r N (p + q) ≤ truncated_valuation_weighted_sum ν r N p + truncated_valuation_weighted_sum ν r N q := by
  unfold truncated_valuation_weighted_sum
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (map_add_le_add ν _ _) (pow_nonneg hr k)

theorem trunc_neg_eq (N : ℕ) (q : PowerSeries R) : truncated_valuation_weighted_sum ν r N (-q) = truncated_valuation_weighted_sum ν r N q := by
  unfold truncated_valuation_weighted_sum
  simp only [map_neg, map_neg_eq_map]

theorem trunc_sub_le_add (hr : 0 ≤ r) (N : ℕ) (p q : PowerSeries R) :
    truncated_valuation_weighted_sum ν r N (p - q) ≤ truncated_valuation_weighted_sum ν r N p + truncated_valuation_weighted_sum ν r N q := by
  rw [sub_eq_add_neg, ← trunc_neg_eq ν (q := q)]
  exact truncated_sum_subadditive ν hr N p (-q)

theorem trunc_const_mul_le (hr : 0 ≤ r) (N : ℕ) (c : R) (q : PowerSeries R) :
    truncated_valuation_weighted_sum ν r N (C c * q) ≤ ν c * truncated_valuation_weighted_sum ν r N q := by
  unfold truncated_valuation_weighted_sum
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [coeff_C_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul ν _ _) (pow_nonneg hr k)

theorem trunc_finset_sum_le (hr : 0 ≤ r) (N : ℕ) {ι : Type} (s : Finset ι) (p : ι → PowerSeries R) :
    truncated_valuation_weighted_sum ν r N (∑ i ∈ s, p i) ≤ ∑ i ∈ s, truncated_valuation_weighted_sum ν r N (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [truncated_valuation_weighted_sum]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (truncated_sum_subadditive ν hr N _ _).trans (add_le_add le_rfl ih)

theorem trunc_one_le_one (hν : ν 1 ≤ 1) (N : ℕ) : truncated_valuation_weighted_sum ν r N 1 ≤ 1 := by
  unfold truncated_valuation_weighted_sum
  rw [sum_range_succ']
  simp only [coeff_one, pow_zero, mul_one, ite_true]
  rw [sum_eq_zero fun k _ => by simp]
  simpa using hν

theorem trunc_X_mul_succ (N : ℕ) (q : PowerSeries R) :
    truncated_valuation_weighted_sum ν r (N + 1) (X * q) = r * truncated_valuation_weighted_sum ν r N q := by
  unfold truncated_valuation_weighted_sum
  rw [sum_range_succ', mul_sum]
  simp only [coeff_succ_X_mul, coeff_zero_X_mul, map_zero, zero_mul, add_zero, pow_succ]
  exact sum_congr rfl fun k _ => by ring

private theorem trunc_X_mul_zero (q : PowerSeries R) : truncated_valuation_weighted_sum ν r 0 (X * q) = 0 := by
  simp [truncated_valuation_weighted_sum, coeff_zero_X_mul]

theorem trunc_X_mul_le (hr : 0 ≤ r) (N : ℕ) (q : PowerSeries R) :
    truncated_valuation_weighted_sum ν r N (X * q) ≤ r * truncated_valuation_weighted_sum ν r N q := by
  cases N with
  | zero => rw [trunc_X_mul_zero]; exact mul_nonneg hr (truncated_valuation_sum_nonneg ν hr _ _)
  | succ N =>
    rw [trunc_X_mul_succ]
    exact mul_le_mul_of_nonneg_left (truncated_sum_monotone_in_N ν hr (by omega) q) hr

theorem trunc_X_pow_mul_le (hr : 0 ≤ r) (N j : ℕ) (q : PowerSeries R) :
    truncated_valuation_weighted_sum ν r N (X ^ j * q) ≤ r ^ j * truncated_valuation_weighted_sum ν r N q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (trunc_X_mul_le ν hr N _).trans (mul_le_mul_of_nonneg_left ih hr)

theorem trunc_X_pow_mul_succ_le (hr : 0 ≤ r) (N : ℕ) {j : ℕ} (hj : 1 ≤ j) (q : PowerSeries R) :
    truncated_valuation_weighted_sum ν r (N + 1) (X ^ j * q) ≤ r ^ j * truncated_valuation_weighted_sum ν r N q := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [pow_succ', mul_assoc, trunc_X_mul_succ, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (trunc_X_pow_mul_le ν hr N i q) hr

theorem trunc_mul_le (hr : 0 ≤ r) (N : ℕ) (p q : PowerSeries R) :
    truncated_valuation_weighted_sum ν r N (p * q) ≤ truncated_valuation_weighted_sum ν r N p * truncated_valuation_weighted_sum ν r N q := by
  unfold truncated_valuation_weighted_sum
  rw [sum_mul_sum]
  set g : ℕ → ℕ → ℝ := fun i j => (ν (coeff i p) * r ^ i) * (ν (coeff j q) * r ^ j) with hg
  have hg0 : ∀ i j, 0 ≤ g i j := fun i j =>
    mul_nonneg (mul_nonneg (apply_nonneg ν _) (pow_nonneg hr i)) (mul_nonneg (apply_nonneg ν _) (pow_nonneg hr j))
  calc ∑ k ∈ range (N + 1), ν (coeff k (p * q)) * r ^ k
      ≤ ∑ k ∈ range (N + 1), ∑ i ∈ range (k + 1), g i (k - i) := by
        refine sum_le_sum fun k _ => ?_
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine (mul_le_mul_of_nonneg_right (valuation_finite_sum_leq ν _ _) (pow_nonneg hr k)).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [hg, show r ^ k = r ^ i * r ^ (k - i) by rw [← pow_add]; congr 1; omega]
        calc ν (coeff i p * coeff (k - i) q) * (r ^ i * r ^ (k - i))
            ≤ ν (coeff i p) * ν (coeff (k - i) q) * (r ^ i * r ^ (k - i)) :=
              mul_le_mul_of_nonneg_right (map_mul_le_mul ν _ _) (mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _))
          _ = ν (coeff i p) * r ^ i * (ν (coeff (k - i) q) * r ^ (k - i)) := by ring
    _ = ∑ i ∈ range (N + 1), ∑ k ∈ Ico i (N + 1), g i (k - i) := by
        simp only [range_eq_Ico]
        exact (sum_Ico_Ico_comm 0 (N + 1) fun i k => g i (k - i)).symm
    _ ≤ ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), g i j := by
        refine sum_le_sum fun i hi => ?_
        rw [sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]
        exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
          fun j _ _ => hg0 i j

theorem trunc_mul_succ_le (hr : 0 ≤ r) (N : ℕ) {p : PowerSeries R} (hp : constantCoeff p = 0)
    (q : PowerSeries R) :
    truncated_valuation_weighted_sum ν r (N + 1) (p * q) ≤ truncated_valuation_weighted_sum ν r (N + 1) p * truncated_valuation_weighted_sum ν r N q := by
  obtain ⟨p', rfl⟩ := X_dvd_iff.mpr hp
  rw [mul_assoc, trunc_X_mul_succ, trunc_X_mul_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (trunc_mul_le ν hr N p' q) hr

theorem trunc_pow_le (hν : ν 1 ≤ 1) (hr : 0 ≤ r) (N n : ℕ) (p : PowerSeries R) :
    truncated_valuation_weighted_sum ν r N (p ^ n) ≤ truncated_valuation_weighted_sum ν r N p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact trunc_one_le_one ν hν N
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (trunc_mul_le ν hr N _ _).trans (mul_le_mul_of_nonneg_right ih (truncated_valuation_sum_nonneg ν hr N p))

theorem trunc_congr {N : ℕ} {p q : PowerSeries R} (h : ∀ k ≤ N, coeff k p = coeff k q) :
    truncated_valuation_weighted_sum ν r N p = truncated_valuation_weighted_sum ν r N q :=
  sum_congr rfl fun k hk => by rw [h k (Nat.lt_succ_iff.mp (mem_range.mp hk))]

private theorem trunc_inverse_le_two (hν : ν 1 ≤ 1) (hr : 0 ≤ r) {W V : PowerSeries R} (hWV : W * V = 1)
    (implies_sum_bounds : constantCoeff W = 1) (hW : ∀ N, truncated_valuation_weighted_sum ν r N (W - 1) ≤ 1 / 2) (N : ℕ) :
    truncated_valuation_weighted_sum ν r N V ≤ 2 := by
  have hV : V = 1 - (W - 1) * V := by rw [sub_mul, hWV, one_mul]; ring
  have h0 : constantCoeff (W - 1) = 0 := by simp [implies_sum_bounds]
  induction N with
  | zero =>
    have hc : coeff 0 V = 1 := by
      have := congrArg constantCoeff hWV
      rw [map_mul, implies_sum_bounds, one_mul, map_one] at this
      simpa using this
    simp only [truncated_valuation_weighted_sum, zero_add, range_one, sum_singleton, hc, pow_zero, mul_one]
    linarith
  | succ N ih =>
    rw [hV]
    calc truncated_valuation_weighted_sum ν r (N + 1) (1 - (W - 1) * V)
        ≤ truncated_valuation_weighted_sum ν r (N + 1) 1 + truncated_valuation_weighted_sum ν r (N + 1) ((W - 1) * V) := trunc_sub_le_add ν hr _ _ _
      _ ≤ 1 + 1 / 2 * 2 := by
        refine add_le_add (trunc_one_le_one ν hν _) ?_
        refine (trunc_mul_succ_le ν hr N h0 V).trans ?_
        exact mul_le_mul (hW _) ih (truncated_valuation_sum_nonneg ν hr _ _) (by norm_num)
      _ = 2 := by norm_num

theorem trunc_inverse_pow_coeff_bound (hν : ν 1 ≤ 1) (hr : 0 < r) {W V : PowerSeries R} (hWV : W * V = 1)
    (implies_sum_bounds : constantCoeff W = 1) (hW : ∀ N, truncated_valuation_weighted_sum ν r N (W - 1) ≤ 1 / 2) (j n : ℕ) :
    ν (coeff n (W ^ j)) ≤ 2 ^ j / r ^ n ∧ ν (coeff n (V ^ j)) ≤ 2 ^ j / r ^ n := by
  have hrn : 0 < r ^ n := pow_pos hr n
  have key : ∀ q : PowerSeries R, truncated_valuation_weighted_sum ν r n q ≤ 2 → ν (coeff n (q ^ j)) ≤ 2 ^ j / r ^ n := by
    intro q hq
    rw [le_div_iff₀ hrn]
    refine (single_coeff_leq_truncated_sum ν hr.le le_rfl _).trans ?_
    exact (trunc_pow_le ν hν hr.le n j q).trans
      (pow_le_pow_left₀ (truncated_valuation_sum_nonneg ν hr.le n q) hq j)
  refine ⟨key W ?_, key V (trunc_inverse_le_two ν hν hr.le hWV implies_sum_bounds hW n)⟩
  calc truncated_valuation_weighted_sum ν r n W = truncated_valuation_weighted_sum ν r n (1 + (W - 1)) := by rw [add_sub_cancel]
    _ ≤ truncated_valuation_weighted_sum ν r n 1 + truncated_valuation_weighted_sum ν r n (W - 1) := truncated_sum_subadditive  ν hr.le _ _ _
    _ ≤ 1 + 1 / 2 := add_le_add (trunc_one_le_one ν hν n) (hW n)
    _ ≤ 2 := by norm_num

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.truncated_valuation_estimates
