import Mathlib

noncomputable section

open PowerSeries Finset

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.truncated_weighted_norm

section

variable {E : Type} [Field E] {v : AbsoluteValue E ℝ} {r : ℝ}

variable (v) in
private def house_weighted_sum (r : ℝ) (W : ℕ) (q : PowerSeries E) : ℝ :=
  ∑ k ∈ range (W + 1), v (coeff k q) * r ^ k

private theorem house_weighted_sum_nonneg (hr : 0 ≤ r) (W : ℕ) (q : PowerSeries E) : 0 ≤ house_weighted_sum v r W q :=
  sum_nonneg fun k _ => mul_nonneg (v.nonneg _) (pow_nonneg hr k)

private theorem coeff_term_le_truncated_norm (hr : 0 ≤ r) {W k : ℕ} (hk : k ≤ W) (q : PowerSeries E) :
    v (coeff k q) * r ^ k ≤ house_weighted_sum v r W q :=
  single_le_sum (f := fun k => v (coeff k q) * r ^ k) (fun k _ => mul_nonneg (v.nonneg _) (pow_nonneg hr k))
    (mem_range.mpr (by omega))

private theorem truncated_norm_monotone_in_W (hr : 0 ≤ r) {W W' : ℕ} (h : W ≤ W') (q : PowerSeries E) :
    house_weighted_sum v r W q ≤ house_weighted_sum v r W' q :=
  sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
    fun k _ _ => mul_nonneg (v.nonneg _) (pow_nonneg hr k)

private theorem truncated_norm_add_le (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries E) :
    house_weighted_sum v r W (p + q) ≤ house_weighted_sum v r W p + house_weighted_sum v r W q := by
  unfold house_weighted_sum
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (v.add_le _ _) (pow_nonneg hr k)

private theorem truncated_norm_neg (W : ℕ) (q : PowerSeries E) : house_weighted_sum v r W (-q) = house_weighted_sum v r W q := by
  unfold house_weighted_sum
  simp only [map_neg, AbsoluteValue.map_neg]

private theorem truncated_norm_sub_le (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries E) :
    house_weighted_sum v r W (p - q) ≤ house_weighted_sum v r W p + house_weighted_sum v r W q := by
  rw [sub_eq_add_neg, ← truncated_norm_neg (q := q)]
  exact truncated_norm_add_le hr W p (-q)

private theorem truncated_norm_smul_eq (W : ℕ) (c : E) (q : PowerSeries E) :
    house_weighted_sum v r W (C c * q) = v c * house_weighted_sum v r W q := by
  unfold house_weighted_sum
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul, map_mul, mul_assoc]

private theorem truncated_norm_finset_sum_le (hr : 0 ≤ r) (W : ℕ) {ι : Type} (s : Finset ι) (p : ι → PowerSeries E) :
    house_weighted_sum v r W (∑ i ∈ s, p i) ≤ ∑ i ∈ s, house_weighted_sum v r W (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [house_weighted_sum]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (truncated_norm_add_le hr W _ _).trans (add_le_add_right ih _)

private theorem weight_one_eq_one (W : ℕ) : house_weighted_sum v r W 1 = 1 := by
  unfold house_weighted_sum
  rw [sum_range_succ']
  simp [coeff_one]

private theorem norm_mul_X_succ (W : ℕ) (q : PowerSeries E) :
    house_weighted_sum v r (W + 1) (X * q) = r * house_weighted_sum v r W q := by
  unfold house_weighted_sum
  rw [sum_range_succ', mul_sum]
  simp only [coeff_succ_X_mul, coeff_zero_X_mul, map_zero, zero_mul, add_zero, pow_succ]
  exact sum_congr rfl fun k _ => by ring

private theorem norm_mul_X_zero (q : PowerSeries E) : house_weighted_sum v r 0 (X * q) = 0 := by
  simp [house_weighted_sum, coeff_zero_X_mul]

private theorem truncated_norm_X_mul_le (hr : 0 ≤ r) (W : ℕ) (q : PowerSeries E) :
    house_weighted_sum v r W (X * q) ≤ r * house_weighted_sum v r W q := by
  cases W with
  | zero => rw [norm_mul_X_zero]; exact mul_nonneg hr (house_weighted_sum_nonneg hr _ _)
  | succ W =>
    rw [norm_mul_X_succ]
    exact mul_le_mul_of_nonneg_left (truncated_norm_monotone_in_W hr (by omega) q) hr

private theorem norm_mul_pow_X_le (hr : 0 ≤ r) (W j : ℕ) (q : PowerSeries E) :
    house_weighted_sum v r W (X ^ j * q) ≤ r ^ j * house_weighted_sum v r W q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (truncated_norm_X_mul_le hr W _).trans (mul_le_mul_of_nonneg_left ih hr)

private theorem norm_mul_pow_X_succ_le (hr : 0 ≤ r) (W : ℕ) {j : ℕ} (hj : 1 ≤ j) (q : PowerSeries E) :
    house_weighted_sum v r (W + 1) (X ^ j * q) ≤ r ^ j * house_weighted_sum v r W q := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [pow_succ', mul_assoc, norm_mul_X_succ, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_mul_pow_X_le hr W i q) hr

private theorem truncated_norm_mul_le (hr : 0 ≤ r) (W : ℕ) (p q : PowerSeries E) :
    house_weighted_sum v r W (p * q) ≤ house_weighted_sum v r W p * house_weighted_sum v r W q := by
  unfold house_weighted_sum
  rw [sum_mul_sum]
  set g : ℕ → ℕ → ℝ := fun i j => (v (coeff i p) * r ^ i) * (v (coeff j q) * r ^ j) with hg
  have hg0 : ∀ i j, 0 ≤ g i j := fun i j =>
    mul_nonneg (mul_nonneg (v.nonneg _) (pow_nonneg hr i)) (mul_nonneg (v.nonneg _) (pow_nonneg hr j))
  calc ∑ k ∈ range (W + 1), v (coeff k (p * q)) * r ^ k
      ≤ ∑ k ∈ range (W + 1), ∑ i ∈ range (k + 1), g i (k - i) := by
        refine sum_le_sum fun k _ => ?_
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine (mul_le_mul_of_nonneg_right (v.sum_le _ _) (pow_nonneg hr k)).trans (le_of_eq ?_)
        rw [sum_mul]
        refine sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [hg, map_mul, show r ^ k = r ^ i * r ^ (k - i) by rw [← pow_add]; congr 1; omega]
        ring
    _ = ∑ i ∈ range (W + 1), ∑ k ∈ Ico i (W + 1), g i (k - i) := by
        simp only [range_eq_Ico]
        exact (sum_Ico_Ico_comm 0 (W + 1) fun i k => g i (k - i)).symm
    _ ≤ ∑ i ∈ range (W + 1), ∑ j ∈ range (W + 1), g i j := by
        refine sum_le_sum fun i hi => ?_
        rw [sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]
        exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
          fun j _ _ => hg0 i j

private theorem norm_mul_zero_const_succ_le (hr : 0 ≤ r) (W : ℕ) {p q : PowerSeries E} (hp : constantCoeff p = 0)
    (hq : constantCoeff q = 0) : house_weighted_sum v r (W + 1) (p * q) ≤ house_weighted_sum v r W p * house_weighted_sum v r W q := by
  obtain ⟨p', rfl⟩ := X_dvd_iff.mpr hp
  obtain ⟨q', rfl⟩ := X_dvd_iff.mpr hq
  rw [show X * p' * (X * q') = X * (X * (p' * q')) by ring, norm_mul_X_succ]
  cases W with
  | zero => rw [norm_mul_X_zero, norm_mul_X_zero]; simp
  | succ W =>
    rw [norm_mul_X_succ, norm_mul_X_succ, norm_mul_X_succ]
    calc r * (r * house_weighted_sum v r W (p' * q'))
        ≤ r * (r * (house_weighted_sum v r W p' * house_weighted_sum v r W q')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (truncated_norm_mul_le hr W p' q') hr) hr
      _ = r * house_weighted_sum v r W p' * (r * house_weighted_sum v r W q') := by ring

private theorem truncated_norm_pow_le (hr : 0 ≤ r) (W n : ℕ) (p : PowerSeries E) :
    house_weighted_sum v r W (p ^ n) ≤ house_weighted_sum v r W p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, weight_one_eq_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (truncated_norm_mul_le hr W _ _).trans
      (mul_le_mul_of_nonneg_right ih (house_weighted_sum_nonneg hr W p))

private theorem norm_mul_one_sub_le (hr : 0 ≤ r) (W : ℕ) {p q : PowerSeries E} {x y : ℝ}
    (hp : house_weighted_sum v r W (p - 1) ≤ x) (hq : house_weighted_sum v r W (q - 1) ≤ y) :
    house_weighted_sum v r W (p * q - 1) ≤ (1 + x) * (1 + y) - 1 := by
  have h0p := house_weighted_sum_nonneg (v := v) hr W (p - 1)
  have h0q := house_weighted_sum_nonneg (v := v) hr W (q - 1)
  rw [show p * q - 1 = (p - 1) * (q - 1) + (p - 1) + (q - 1) by ring]
  calc house_weighted_sum v r W ((p - 1) * (q - 1) + (p - 1) + (q - 1))
      ≤ house_weighted_sum v r W (p - 1) * house_weighted_sum v r W (q - 1) + house_weighted_sum v r W (p - 1)
          + house_weighted_sum v r W (q - 1) :=
        (truncated_norm_add_le hr W _ _).trans (add_le_add_left ((truncated_norm_add_le hr W _ _).trans
          (add_le_add_left (truncated_norm_mul_le hr W _ _) _)) _)
    _ ≤ x * y + x + y := by nlinarith
    _ = (1 + x) * (1 + y) - 1 := by ring

private theorem one_plus_x_pow_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 + x) ^ n - 1 ≤ x * (2 ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ (1 + x) ^ n := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    nlinarith

private theorem norm_pow_one_sub_le (hr : 0 ≤ r) (W : ℕ) {p : PowerSeries E} {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hp : house_weighted_sum v r W (p - 1) ≤ x) (n : ℕ) : house_weighted_sum v r W (p ^ n - 1) ≤ x * 2 ^ n := by
  have key : house_weighted_sum v r W (p ^ n - 1) ≤ (1 + x) ^ n - 1 := by
    induction n with
    | zero => simp [house_weighted_sum]
    | succ n ih =>
      rw [pow_succ]
      exact (norm_mul_one_sub_le hr W ih hp).trans (le_of_eq (by ring))
  have := one_plus_x_pow_sub_le hx0 hx1 n
  nlinarith

private theorem weight_unit_power_series_bound {q : PowerSeries E} (hq : constantCoeff q = 1) {B c : ℝ}
    (hB : 0 < B) (hc : 2 ≤ c) (W : ℕ) (h_choose_property : ∀ k ≤ W, v (coeff k q) ≤ B ^ k) :
    house_weighted_sum v (1 / (B * c)) W (q - 1) ≤ 2 / c := by
  have hc0 : 0 < c := by linarith
  unfold house_weighted_sum
  rw [sum_range_succ']
  have h0 : coeff 0 (q - 1) = 0 := by simp [hq]
  rw [h0, map_zero, zero_mul, add_zero]
  calc ∑ k ∈ range W, v (coeff (k + 1) (q - 1)) * (1 / (B * c)) ^ (k + 1)
      ≤ ∑ k ∈ range W, (1 / c) * (1 / 2) ^ k := by
        refine sum_le_sum fun k hk => ?_
        have hk' : k + 1 ≤ W := mem_range.mp hk
        simp only [map_sub, coeff_one, Nat.add_one_ne_zero, ↓reduceIte, sub_zero]
        calc v (coeff (k + 1) q) * (1 / (B * c)) ^ (k + 1) ≤ B ^ (k + 1) * (1 / (B * c)) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right (h_choose_property _ hk') (by positivity)
          _ = (1 / c) * (1 / c) ^ k := by rw [← mul_pow, ← pow_succ']; congr 1; field_simp
          _ ≤ (1 / c) * (1 / 2) ^ k := by
              gcongr
    _ = (1 / c) * ∑ k ∈ range W, (1 / 2 : ℝ) ^ k := by rw [mul_sum]
    _ ≤ (1 / c) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le W) (by positivity)
    _ = 2 / c := by ring

end

private theorem coefficient_sum_bound_truncated_weighted_norm {E : Type} [Field E] (v : AbsoluteValue E ℝ) {ι : Type} (L : Finset ι) (h : ι → E) (w e f : ι → ℕ) (a b : ℕ)
    (Y Z : PowerSeries E) (B : ℝ) (log_height_nonneg_4 : PowerSeries.constantCoeff Y = 1) (h_z_nonneg : PowerSeries.constantCoeff Z = 1)
    (hrel : Z ^ a - Y ^ b + ∑ i ∈ L, PowerSeries.C (h i) * PowerSeries.X ^ w i * Y ^ e i * Z ^ f i = 0)
    (hw : ∀ i ∈ L, 1 ≤ w i ∧ w i ≤ a * b) (hinj : Set.InjOn w L) (he : ∀ i ∈ L, e i ≤ b) (hf : ∀ i ∈ L, f i ≤ a)
    (hB : 0 < B) (hY : ∀ k, v (PowerSeries.coeff k Y) ≤ B ^ k) (morphism_evaluation_at_points : ∀ k ≤ a * b, v (PowerSeries.coeff k Z) ≤ B ^ k) (ha : 1 ≤ a) :
    ∑ i ∈ L, v (h i) * (1 / (B * (8 * 2 ^ a * 2 ^ b))) ^ w i ≤ 1 := by
  classical
  set t : ℝ := 2 ^ a with ht
  set u : ℝ := 2 ^ b with hu
  have height_of_pair_u_one : 2 ≤ t := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
  set c0 : ℝ := 8 * t * u with hc0
  have h_c0_ne_zero : 2 ≤ c0 := by nlinarith
  set ρ : ℝ := 1 / (B * c0) with hρ
  have h_delta_bound_3 : 0 ≤ ρ := by positivity
  have trace_zero_x : house_weighted_sum v ρ (a * b) (Y - 1) ≤ 2 / c0 :=
    weight_unit_power_series_bound log_height_nonneg_4 hB h_c0_ne_zero (a * b) fun k _ => hY k
  have threshold_bound_3 : house_weighted_sum v ρ (a * b) (Z - 1) ≤ 2 / c0 :=
    weight_unit_power_series_bound h_z_nonneg hB h_c0_ne_zero (a * b) morphism_evaluation_at_points
  have pi_ne_zero_2 : 0 ≤ 2 / c0 := by positivity
  have h_level_bound_2 : 2 / c0 ≤ 1 := by rw [div_le_one (by linarith)]; exact h_c0_ne_zero
  have hxu : 2 / c0 * u = 1 / (4 * t) := by rw [hc0]; field_simp; ring
  have hxt : 2 / c0 * t = 1 / (4 * u) := by rw [hc0]; field_simp; ring
  have h_inv_bound : 1 / (4 * t) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have inv_four_u_le_inv_four : 1 / (4 * u) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h_kappa_prop : house_weighted_sum v ρ (a * b) (Y ^ b - 1) ≤ 2 / c0 * u :=
    norm_pow_one_sub_le h_delta_bound_3 (a * b) pi_ne_zero_2 h_level_bound_2 trace_zero_x b
  have h_nonneg_product_17 : house_weighted_sum v ρ (a * b) (Z ^ a - 1) ≤ 2 / c0 * t :=
    norm_pow_one_sub_le h_delta_bound_3 (a * b) pi_ne_zero_2 h_level_bound_2 threshold_bound_3 a
  have hP : ∀ i ∈ L, house_weighted_sum v ρ (a * b) (Y ^ e i * Z ^ f i - 1) ≤ 1 / 2 := by
    intro i hi
    have h1 := norm_pow_one_sub_le h_delta_bound_3 (a * b) pi_ne_zero_2 h_level_bound_2 trace_zero_x (e i)
    have h2 := norm_pow_one_sub_le h_delta_bound_3 (a * b) pi_ne_zero_2 h_level_bound_2 threshold_bound_3 (f i)
    have coroot_commutes_with_other_e : (2 : ℝ) ^ e i ≤ u := pow_le_pow_right₀ (by norm_num) (he i hi)
    have hf' : (2 : ℝ) ^ f i ≤ t := pow_le_pow_right₀ (by norm_num) (hf i hi)
    have hx1 : 2 / c0 * 2 ^ e i ≤ 1 / 8 := by
      calc 2 / c0 * 2 ^ e i ≤ 2 / c0 * u := mul_le_mul_of_nonneg_left coroot_commutes_with_other_e pi_ne_zero_2
        _ ≤ 1 / 8 := by rw [hxu]; exact h_inv_bound
    have hx2 : 2 / c0 * 2 ^ f i ≤ 1 / 4 := by
      calc 2 / c0 * 2 ^ f i ≤ 2 / c0 * t := mul_le_mul_of_nonneg_left hf' pi_ne_zero_2
        _ ≤ 1 / 4 := by rw [hxt]; exact inv_four_u_le_inv_four
    have j_inv_variant_div : 0 ≤ 2 / c0 * 2 ^ e i := by positivity
    have h_mem_support : 0 ≤ 2 / c0 * 2 ^ f i := by positivity
    refine (norm_mul_one_sub_le h_delta_bound_3 (a * b) h1 h2).trans ?_
    nlinarith
  set S := ∑ i ∈ L, v (h i) * ρ ^ w i with hS
  set Φ : PowerSeries E := ∑ i ∈ L, C (h i) * X ^ w i with hΦ
  set D : PowerSeries E := ∑ i ∈ L, C (h i) * (X ^ w i * (Y ^ e i * Z ^ f i - 1)) with hD
  have phi_in_coset : Φ = (Y ^ b - 1) - (Z ^ a - 1) - D := by
    have hsplit : ∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i = Φ + D := by
      rw [hΦ, hD, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    linear_combination hrel - hsplit
  have hcoeff : ∀ i ∈ L, coeff (w i) Φ = h i := by
    intro i hi
    rw [hΦ, map_sum]
    simp only [coeff_C_mul_X_pow]
    rw [sum_eq_single i]
    · simp
    · intro j hj hji
      rw [ite_eq_right_iff]
      intro heq
      exact absurd (hinj hj hi heq.symm) hji
    · intro hi'
      exact absurd hi hi'
  have norm_bound_6 : S ≤ house_weighted_sum v ρ (a * b) Φ := by
    calc S = ∑ i ∈ L, v (coeff (w i) Φ) * ρ ^ w i := sum_congr rfl fun i hi => by rw [hcoeff i hi]
      _ = ∑ k ∈ L.image w, v (coeff k Φ) * ρ ^ k := (sum_image (f := fun k => v (coeff k Φ) * ρ ^ k) fun x hx y hy hxy => hinj hx hy hxy).symm
      _ ≤ house_weighted_sum v ρ (a * b) Φ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => mul_nonneg (v.nonneg _) (pow_nonneg h_delta_bound_3 k)
        intro k hk
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
        exact mem_range.mpr (by have := (hw i hi).2; omega)
  have h_obtain_mid : house_weighted_sum v ρ (a * b) D ≤ S / 2 := by
    calc house_weighted_sum v ρ (a * b) D
        ≤ ∑ i ∈ L, house_weighted_sum v ρ (a * b) (C (h i) * (X ^ w i * (Y ^ e i * Z ^ f i - 1))) :=
          truncated_norm_finset_sum_le h_delta_bound_3 _ _ _
      _ ≤ ∑ i ∈ L, v (h i) * ρ ^ w i * (1 / 2) := by
          refine sum_le_sum fun i hi => ?_
          rw [truncated_norm_smul_eq, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
          exact (norm_mul_pow_X_le h_delta_bound_3 _ _ _).trans
            (mul_le_mul_of_nonneg_left (hP i hi) (pow_nonneg h_delta_bound_3 _))
      _ = S / 2 := by rw [hS, ← sum_mul]; ring
  have weighted_sum_bound_5 : house_weighted_sum v ρ (a * b) Φ ≤ 2 / c0 * u + 2 / c0 * t + S / 2 := by
    rw [phi_in_coset]
    refine (truncated_norm_sub_le h_delta_bound_3 _ _ _).trans ?_
    have := truncated_norm_sub_le (v := v) h_delta_bound_3 (a * b) (Y ^ b - 1) (Z ^ a - 1)
    linarith
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => mul_nonneg (v.nonneg _) (pow_nonneg h_delta_bound_3 _)
  linarith

theorem coeff_growth_bound {E : Type} [Field E] (v : AbsoluteValue E ℝ) {ι : Type} (L : Finset ι) (h : ι → E) (w e f : ι → ℕ) (a b : ℕ)
    (Y Z : PowerSeries E) (B : ℝ) (log_height_nonneg_4 : PowerSeries.constantCoeff Y = 1) (h_z_nonneg : PowerSeries.constantCoeff Z = 1)
    (hrel : Z ^ a - Y ^ b + ∑ i ∈ L, PowerSeries.C (h i) * PowerSeries.X ^ w i * Y ^ e i * Z ^ f i = 0)
    (hw : ∀ i ∈ L, 1 ≤ w i ∧ w i ≤ a * b) (hinj : Set.InjOn w L) (he : ∀ i ∈ L, e i ≤ b) (hf : ∀ i ∈ L, f i ≤ a)
    (hB : 0 < B) (hY : ∀ k, v (PowerSeries.coeff k Y) ≤ B ^ k) (morphism_evaluation_at_points : ∀ k ≤ a * b, v (PowerSeries.coeff k Z) ≤ B ^ k)
    (hva : 1 ≤ v a) (k : ℕ) : v (PowerSeries.coeff k Z) ≤ (B * 2 ^ (4 * a + 2 * b + 6)) ^ k := by
  classical
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0
      norm_num at hva
    · exact h0
  have hS := coefficient_sum_bound_truncated_weighted_norm v L h w e f a b Y Z B log_height_nonneg_4 h_z_nonneg hrel hw hinj he hf hB hY morphism_evaluation_at_points ha
  set t : ℝ := 2 ^ a with ht
  set u : ℝ := 2 ^ b with hu
  have height_of_pair_u_one : 2 ≤ t := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hat : (a : ℝ) ≤ t := by
    rw [ht]
    exact_mod_cast (Nat.lt_two_pow_self).le
  set c0 : ℝ := 8 * t * u with hc0
  set c1 : ℝ := 64 * t ^ 4 * u ^ 2 with hc1
  have h_geom_decay_ne_zero : (2 : ℝ) ^ (4 * a + 2 * b + 6) = c1 := by
    rw [hc1, ht, hu, pow_add, pow_add, pow_mul', pow_mul']
    norm_num
    ring
  have h_c1_ge_two : 2 ≤ c1 := by
    have h1 : 1 ≤ t ^ 4 := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
    have h3 : 1 ≤ t ^ 4 * u ^ 2 := one_le_mul_of_one_le_of_one_le h1 h2
    rw [hc1]
    linarith
  set ρ : ℝ := 1 / (B * c0) with hρ
  set r : ℝ := 1 / (B * c1) with hr
  have h_delta_bound_3 : 0 ≤ ρ := by positivity
  have hr0 : 0 ≤ r := by positivity
  have h_c0_ne_zero_2 : c0 ≠ 0 := by positivity
  have h_c1_ne_zero : c1 ≠ 0 := by positivity
  have h_b_stable : B ≠ 0 := hB.ne'
  have h_exp_ineq : r = ρ * (c0 / c1) := by
    rw [hr, hρ]
    field_simp
  have zero_character_bounded_denominator : 0 ≤ c0 / c1 := by positivity
  have integral_valued_implies_bounded_denominator : c0 / c1 ≤ 1 := by
    rw [div_le_one (by positivity), hc0, hc1]
    have h1 : 1 ≤ t ^ 3 * u := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hu1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * t * u)
    nlinarith
  have hH : ∑ i ∈ L, v (h i) * r ^ w i ≤ c0 / c1 := by
    calc ∑ i ∈ L, v (h i) * r ^ w i ≤ ∑ i ∈ L, v (h i) * ρ ^ w i * (c0 / c1) := by
          refine sum_le_sum fun i hi => ?_
          rw [h_exp_ineq, mul_pow, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
          exact mul_le_mul_of_nonneg_left (pow_le_of_le_one zero_character_bounded_denominator integral_valued_implies_bounded_denominator (by have := (hw i hi).1; omega))
            (pow_nonneg h_delta_bound_3 _)
      _ = (∑ i ∈ L, v (h i) * ρ ^ w i) * (c0 / c1) := by rw [sum_mul]
      _ ≤ 1 * (c0 / c1) := mul_le_mul_of_nonneg_right hS zero_character_bounded_denominator
      _ = c0 / c1 := one_mul _
  have pi_ne_zero_2 : 0 ≤ 2 / c1 := by positivity
  have h_level_bound_2 : 2 / c1 ≤ 1 := by rw [div_le_one (by linarith)]; exact h_c1_ge_two
  have h_exp_neg_small : ∀ W, house_weighted_sum v r W (Y - 1) ≤ 2 / c1 := fun W =>
    weight_unit_power_series_bound log_height_nonneg_4 hB h_c1_ge_two W fun k _ => hY k
  set δ : PowerSeries E := Z - 1 with hδ
  set T : PowerSeries E := ∑ j ∈ range a, (Z ^ j - 1) with hT
  have h_delta_nonneg : constantCoeff δ = 0 := by rw [hδ, map_sub, h_z_nonneg, map_one, sub_self]
  have valuation_subring_integral_2 : constantCoeff T = 0 := by
    rw [hT, map_sum]
    exact sum_eq_zero fun j _ => by rw [map_sub, map_pow, h_z_nonneg, one_pow, map_one, sub_self]
  have fiber_product_construction : C (a : E) * δ = (Y ^ b - 1) - δ * T - ∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i := by
    have hg : (∑ j ∈ range a, Z ^ j) * (Z - 1) = Z ^ a - 1 := geom_sum_mul Z a
    have last_component_5 : ∑ j ∈ range a, Z ^ j = T + C (a : E) := by
      rw [hT, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, map_natCast]
      ring
    rw [last_component_5] at hg
    linear_combination hg + hrel
  set η : ℝ := 1 / (2 * t ^ 2) with hη
  have h_cc_nonzero : 0 ≤ η := by positivity
  have h_eta_bound_5 : η * t ^ 2 = 1 / 2 := by rw [hη]; field_simp
  have eta_le_one_2 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    nlinarith
  have hind : ∀ W, house_weighted_sum v r W δ ≤ η := by
    intro W
    induction W with
    | zero =>
      have : house_weighted_sum v r 0 δ = 0 := by simp [house_weighted_sum, h_delta_nonneg]
      rw [this]
      exact h_cc_nonzero
    | succ W ih =>
      have h_kernel_bound_3 : house_weighted_sum v r W T ≤ a * (η * t) := by
        refine (truncated_norm_finset_sum_le hr0 W _ _).trans ?_
        calc ∑ j ∈ range a, house_weighted_sum v r W (Z ^ j - 1) ≤ ∑ j ∈ range a, η * t := by
              refine sum_le_sum fun j hj => ?_
              refine (norm_pow_one_sub_le hr0 W h_cc_nonzero eta_le_one_2 ih j).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ h_cc_nonzero
              exact pow_le_pow_right₀ (by norm_num) (mem_range.mp hj).le
          _ = a * (η * t) := by rw [sum_const, card_range, nsmul_eq_mul]
      have delta_in_t : house_weighted_sum v r (W + 1) (δ * T) ≤ η * (a * (η * t)) :=
        (norm_mul_zero_const_succ_le hr0 W h_delta_nonneg valuation_subring_integral_2).trans
          (mul_le_mul ih h_kernel_bound_3 (house_weighted_sum_nonneg hr0 W T) h_cc_nonzero)
      have h_kappa_prop : house_weighted_sum v r (W + 1) (Y ^ b - 1) ≤ 2 / c1 * u :=
        norm_pow_one_sub_le hr0 (W + 1) pi_ne_zero_2 h_level_bound_2 (h_exp_neg_small (W + 1)) b
      have hYW : house_weighted_sum v r W Y ≤ 2 := by
        have := truncated_norm_add_le (v := v) hr0 W (Y - 1) 1
        rw [sub_add_cancel, weight_one_eq_one] at this
        linarith [h_exp_neg_small W]
      have hZW : house_weighted_sum v r W Z ≤ 2 := by
        have := truncated_norm_add_le (v := v) hr0 W δ 1
        rw [hδ, sub_add_cancel, weight_one_eq_one] at this
        linarith
      have hsum : house_weighted_sum v r (W + 1) (∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i)
          ≤ c0 / c1 * (u * t) := by
        refine (truncated_norm_finset_sum_le hr0 _ _ _).trans ?_
        calc ∑ i ∈ L, house_weighted_sum v r (W + 1) (C (h i) * X ^ w i * Y ^ e i * Z ^ f i)
            ≤ ∑ i ∈ L, v (h i) * r ^ w i * (u * t) := by
              refine sum_le_sum fun i hi => ?_
              rw [show C (h i) * X ^ w i * Y ^ e i * Z ^ f i = C (h i) * (X ^ w i * (Y ^ e i * Z ^ f i)) by ring,
                truncated_norm_smul_eq, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
              refine (norm_mul_pow_X_succ_le hr0 W (hw i hi).1 _).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
              have tau_im_bound : house_weighted_sum v r W (Y ^ e i) ≤ u :=
                (truncated_norm_pow_le hr0 W _ _).trans ((pow_le_pow_left₀ (house_weighted_sum_nonneg hr0 W Y) hYW _).trans
                  (pow_le_pow_right₀ (by norm_num) (he i hi)))
              have z_eq_eval_sum : house_weighted_sum v r W (Z ^ f i) ≤ t :=
                (truncated_norm_pow_le hr0 W _ _).trans ((pow_le_pow_left₀ (house_weighted_sum_nonneg hr0 W Z) hZW _).trans
                  (pow_le_pow_right₀ (by norm_num) (hf i hi)))
              exact (truncated_norm_mul_le hr0 W _ _).trans
                (mul_le_mul tau_im_bound z_eq_eval_sum (house_weighted_sum_nonneg hr0 W _) (by linarith))
          _ = (∑ i ∈ L, v (h i) * r ^ w i) * (u * t) := by rw [sum_mul]
          _ ≤ c0 / c1 * (u * t) := mul_le_mul_of_nonneg_right hH (by positivity)
      have log_bound_2 : v (a : E) * house_weighted_sum v r (W + 1) δ ≤ 2 / c1 * u + η * (a * (η * t)) + c0 / c1 * (u * t) := by
        rw [← truncated_norm_smul_eq, fiber_product_construction]
        have h1 := truncated_norm_sub_le (v := v) hr0 (W + 1) (Y ^ b - 1 - δ * T)
          (∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i)
        have h2 := truncated_norm_sub_le (v := v) hr0 (W + 1) (Y ^ b - 1) (δ * T)
        linarith
      have e1 : 2 / c1 * u = η * (1 / (16 * t ^ 2 * u)) := by rw [hη, hc1]; field_simp; ring
      have e2 : c0 / c1 * (u * t) = η / 4 := by rw [hη, hc0, hc1]; field_simp; ring
      have eval_one_neg_three_sum_twelve : η * (a * (η * t)) ≤ η / 2 := by
        have h1 : η * (a * (η * t)) ≤ η * (t * (η * t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hat (by positivity)) h_cc_nonzero
        have h2 : η * (t * (η * t)) = η * (η * t ^ 2) := by ring
        rw [h2, h_eta_bound_5] at h1
        linarith
      have eval_one_plus_three_sum_twelve : 1 / (16 * t ^ 2 * u) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hnum : 2 / c1 * u + η * (a * (η * t)) + c0 / c1 * (u * t) ≤ η := by
        rw [e1, e2]
        have := mul_le_mul_of_nonneg_left eval_one_plus_three_sum_twelve h_cc_nonzero
        linarith
      have h_weighted_sum_nonneg_2 := house_weighted_sum_nonneg (v := v) hr0 (W + 1) δ
      have hle := le_mul_of_one_le_left h_weighted_sum_nonneg_2 hva
      linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [coeff_zero_eq_constantCoeff_apply, h_z_nonneg]
  · have h_pair_elim : coeff k Z = coeff k δ := by
      rw [hδ, map_sub, coeff_one]
      simp [hk.ne']
    have h1 : v (coeff k Z) * r ^ k ≤ 1 := by
      rw [h_pair_elim]
      exact ((coeff_term_le_truncated_norm hr0 le_rfl δ).trans (hind k)).trans eta_le_one_2
    rw [h_geom_decay_ne_zero]
    rw [hr, one_div_pow, mul_one_div, div_le_one (by positivity)] at h1
    exact h1

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.truncated_weighted_norm
