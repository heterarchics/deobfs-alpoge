import Mathlib

noncomputable section

open PowerSeries Finset

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.truncated_weighted_norm_sum

variable {R : Type} [CommRing R]

def house_weighted_sum (ν : RingSeminorm R) (r : ℝ) (W : ℕ) (q : PowerSeries R) : ℝ :=
  ∑ k ∈ range (W + 1), ν (coeff k q) * r ^ k

variable {ν : RingSeminorm R} {r : ℝ}

theorem house_weighted_sum_nonneg (hr : 0 ≤ r) (W : ℕ) (q : PowerSeries R) : 0 ≤ house_weighted_sum ν r W q :=
  sum_nonneg fun k _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k)

theorem coeff_term_le_truncated_norm (hr : 0 ≤ r) {W k : ℕ} (hk : k ≤ W) (q : PowerSeries R) :
    ν (coeff k q) * r ^ k ≤ house_weighted_sum ν r W q :=
  single_le_sum (f := fun k => ν (coeff k q) * r ^ k) (fun k _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k))
    (mem_range.mpr (by omega))

theorem truncated_norm_monotone_in_W (hr : 0 ≤ r) {W W' : ℕ} (h : W ≤ W') (q : PowerSeries R) :
    house_weighted_sum ν r W q ≤ house_weighted_sum ν r W' q :=
  sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
    fun k _ _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k)

theorem truncated_norm_add_le (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries R) :
    house_weighted_sum ν r W (p + q) ≤ house_weighted_sum ν r W p + house_weighted_sum ν r W q := by
  unfold house_weighted_sum
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (map_add_le_add ν _ _) (pow_nonneg hr k)

theorem truncated_norm_neg (W : ℕ) (q : PowerSeries R) : house_weighted_sum ν r W (-q) = house_weighted_sum ν r W q := by
  unfold house_weighted_sum
  simp only [map_neg, map_neg_eq_map]

theorem truncated_norm_sub_le (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries R) :
    house_weighted_sum ν r W (p - q) ≤ house_weighted_sum ν r W p + house_weighted_sum ν r W q := by
  rw [sub_eq_add_neg, ← truncated_norm_neg (q := q)]
  exact truncated_norm_add_le hr W p (-q)

theorem truncated_weighted_norm_sum_smul_le (hr : 0 ≤ r) (W : ℕ) (c : R) (q : PowerSeries R) :
    house_weighted_sum ν r W (C c * q) ≤ ν c * house_weighted_sum ν r W q := by
  unfold house_weighted_sum
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [coeff_C_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul ν _ _) (pow_nonneg hr k)

theorem truncated_norm_finset_sum_le (hr : 0 ≤ r) (W : ℕ) {ι : Type} (s : Finset ι) (p : ι → PowerSeries R) :
    house_weighted_sum ν r W (∑ i ∈ s, p i) ≤ ∑ i ∈ s, house_weighted_sum ν r W (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [house_weighted_sum]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (truncated_norm_add_le hr W _ _).trans (add_le_add le_rfl ih)

theorem truncated_weighted_norm_sum_one_le (h1 : ν 1 ≤ 1) (W : ℕ) : house_weighted_sum ν r W 1 ≤ 1 := by
  unfold house_weighted_sum
  rw [sum_range_succ']
  simp only [coeff_one, Nat.add_one_ne_zero, ↓reduceIte, map_zero, zero_mul, sum_const_zero, pow_zero, mul_one,
    zero_add]
  exact h1

private theorem norm_mul_X_succ (W : ℕ) (q : PowerSeries R) :
    house_weighted_sum ν r (W + 1) (X * q) = r * house_weighted_sum ν r W q := by
  unfold house_weighted_sum
  rw [sum_range_succ', mul_sum]
  simp only [coeff_succ_X_mul, coeff_zero_X_mul, map_zero, zero_mul, add_zero, pow_succ]
  exact sum_congr rfl fun k _ => by ring

private theorem norm_mul_X_zero (q : PowerSeries R) : house_weighted_sum ν r 0 (X * q) = 0 := by
  simp [house_weighted_sum, coeff_zero_X_mul]

private theorem truncated_norm_X_mul_le (hr : 0 ≤ r) (W : ℕ) (q : PowerSeries R) :
    house_weighted_sum ν r W (X * q) ≤ r * house_weighted_sum ν r W q := by
  cases W with
  | zero => rw [norm_mul_X_zero]; exact mul_nonneg hr (house_weighted_sum_nonneg hr _ _)
  | succ W =>
    rw [norm_mul_X_succ]
    exact mul_le_mul_of_nonneg_left (truncated_norm_monotone_in_W hr (by omega) q) hr

private theorem norm_mul_pow_X_le (hr : 0 ≤ r) (W j : ℕ) (q : PowerSeries R) :
    house_weighted_sum ν r W (X ^ j * q) ≤ r ^ j * house_weighted_sum ν r W q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (truncated_norm_X_mul_le hr W _).trans (mul_le_mul_of_nonneg_left ih hr)

theorem norm_mul_pow_X_succ_le (hr : 0 ≤ r) (hr1 : r ≤ 1) (W : ℕ) {e : ℕ} (he : 1 ≤ e) (q : PowerSeries R) :
    house_weighted_sum ν r (W + 1) (X ^ e * q) ≤ r * house_weighted_sum ν r W q := by
  obtain ⟨i, rfl⟩ : ∃ i, e = i + 1 := ⟨e - 1, by omega⟩
  rw [pow_succ', mul_assoc, norm_mul_X_succ]
  refine mul_le_mul_of_nonneg_left ((norm_mul_pow_X_le hr W i q).trans ?_) hr
  exact mul_le_of_le_one_left (house_weighted_sum_nonneg hr W q) (pow_le_one₀ hr hr1)

theorem truncated_norm_mul_le (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries R) :
    house_weighted_sum ν r W (p * q) ≤ house_weighted_sum ν r W p * house_weighted_sum ν r W q := by
  unfold house_weighted_sum
  rw [sum_mul_sum]
  set g : ℕ → ℕ → ℝ := fun i j => (ν (coeff i p) * r ^ i) * (ν (coeff j q) * r ^ j) with hg
  have hg0 : ∀ i j, 0 ≤ g i j := fun i j =>
    mul_nonneg (mul_nonneg (apply_nonneg ν _) (pow_nonneg hr i)) (mul_nonneg (apply_nonneg ν _) (pow_nonneg hr j))
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → R), ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi]
      exact (map_add_le_add ν _ _).trans (add_le_add le_rfl ih)
  calc ∑ k ∈ range (W + 1), ν (coeff k (p * q)) * r ^ k
      ≤ ∑ k ∈ range (W + 1), ∑ i ∈ range (k + 1), g i (k - i) := by
        refine sum_le_sum fun k _ => ?_
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine (mul_le_mul_of_nonneg_right (hsum _ _) (pow_nonneg hr k)).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [hg, show r ^ k = r ^ i * r ^ (k - i) by rw [← pow_add]; congr 1; omega]
        calc ν (coeff i p * coeff (k - i) q) * (r ^ i * r ^ (k - i))
            ≤ (ν (coeff i p) * ν (coeff (k - i) q)) * (r ^ i * r ^ (k - i)) :=
              mul_le_mul_of_nonneg_right (map_mul_le_mul ν _ _) (by positivity)
          _ = ν (coeff i p) * r ^ i * (ν (coeff (k - i) q) * r ^ (k - i)) := by ring
    _ = ∑ i ∈ range (W + 1), ∑ k ∈ Ico i (W + 1), g i (k - i) := by
        simp only [range_eq_Ico]
        exact (sum_Ico_Ico_comm 0 (W + 1) fun i k => g i (k - i)).symm
    _ ≤ ∑ i ∈ range (W + 1), ∑ j ∈ range (W + 1), g i j := by
        refine sum_le_sum fun i hi => ?_
        rw [sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]
        exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
          fun j _ _ => hg0 i j

theorem norm_mul_zero_const_succ_le (hr : 0 ≤ r) (W : ℕ) {p q : PowerSeries R} (hp : constantCoeff p = 0)
    (hq : constantCoeff q = 0) : house_weighted_sum ν r (W + 1) (p * q) ≤ house_weighted_sum ν r W p * house_weighted_sum ν r W q := by
  obtain ⟨p', rfl⟩ := X_dvd_iff.mpr hp
  obtain ⟨q', rfl⟩ := X_dvd_iff.mpr hq
  rw [show X * p' * (X * q') = X * (X * (p' * q')) by ring, norm_mul_X_succ]
  cases W with
  | zero => rw [norm_mul_X_zero, norm_mul_X_zero]; simp
  | succ W =>
    rw [norm_mul_X_succ, norm_mul_X_succ, norm_mul_X_succ]
    calc r * (r * house_weighted_sum ν r W (p' * q'))
        ≤ r * (r * (house_weighted_sum ν r W p' * house_weighted_sum ν r W q')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (truncated_norm_mul_le hr W p' q') hr) hr
      _ = r * house_weighted_sum ν r W p' * (r * house_weighted_sum ν r W q') := by ring

private theorem norm_mul_one_sub_le (hr : 0 ≤ r) (W : ℕ) {p q : PowerSeries R} {x y : ℝ}
    (hp : house_weighted_sum ν r W (p - 1) ≤ x) (hq : house_weighted_sum ν r W (q - 1) ≤ y) :
    house_weighted_sum ν r W (p * q - 1) ≤ (1 + x) * (1 + y) - 1 := by
  have h0p := house_weighted_sum_nonneg (ν := ν) hr W (p - 1)
  have h0q := house_weighted_sum_nonneg (ν := ν) hr W (q - 1)
  rw [show p * q - 1 = (p - 1) * (q - 1) + (p - 1) + (q - 1) by ring]
  calc house_weighted_sum ν r W ((p - 1) * (q - 1) + (p - 1) + (q - 1))
      ≤ house_weighted_sum ν r W (p - 1) * house_weighted_sum ν r W (q - 1) + house_weighted_sum ν r W (p - 1)
          + house_weighted_sum ν r W (q - 1) :=
        (truncated_norm_add_le hr W _ _).trans (add_le_add_left ((truncated_norm_add_le hr W _ _).trans
          (add_le_add_left (truncated_norm_mul_le hr W _ _) _)) _)
    _ ≤ x * y + x + y := by nlinarith
    _ = (1 + x) * (1 + y) - 1 := by ring

theorem norm_pow_one_sub_le (hr : 0 ≤ r) (W : ℕ) {p : PowerSeries R} {x : ℝ}
    (hp : house_weighted_sum ν r W (p - 1) ≤ x) (n : ℕ) : house_weighted_sum ν r W (p ^ n - 1) ≤ (1 + x) ^ n - 1 := by
  induction n with
  | zero => simp [house_weighted_sum]
  | succ n ih =>
    rw [pow_succ]
    exact (norm_mul_one_sub_le hr W ih hp).trans (le_of_eq (by ring))

theorem truncated_norm_pow_le (hr : 0 ≤ r) (h1 : ν 1 ≤ 1) (W : ℕ) {p : PowerSeries R} {x : ℝ}
    (hp : house_weighted_sum ν r W (p - 1) ≤ x) (n : ℕ) : house_weighted_sum ν r W (p ^ n) ≤ (1 + x) ^ n := by
  have h := norm_pow_one_sub_le hr W hp n
  calc house_weighted_sum ν r W (p ^ n) = house_weighted_sum ν r W (1 + (p ^ n - 1)) := by rw [add_sub_cancel]
    _ ≤ house_weighted_sum ν r W 1 + house_weighted_sum ν r W (p ^ n - 1) := truncated_norm_add_le        hr W _ _
    _ ≤ 1 + ((1 + x) ^ n - 1) := add_le_add (truncated_weighted_norm_sum_one_le h1 W) h
    _ = (1 + x) ^ n := by ring

theorem one_plus_x_pow_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 + x) ^ n - 1 ≤ n * 2 ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (1 + x) ^ n ≤ 2 ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have h3 : ((1 + x) ^ n - 1) * (1 + x) ≤ (n * 2 ^ n * x) * 2 :=
      mul_le_mul ih (by linarith) (by linarith) (by positivity)
    push_cast
    rw [pow_succ, pow_succ]
    nlinarith

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.truncated_weighted_norm_sum
