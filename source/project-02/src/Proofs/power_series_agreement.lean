import Mathlib

noncomputable section

open PowerSeries Finset

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.power_series_agreement

variable {R : Type} [CommRing R]

private def agree_up_to_degree (n : ℕ) (p q : PowerSeries R) : Prop := ∀ i < n, coeff i p = coeff i q

private theorem agree_up_to_degree.mono {n m : ℕ} {p q : PowerSeries R} (h : agree_up_to_degree n p q) (hm : m ≤ n) :
    agree_up_to_degree m p q := fun i hi => h i (by omega)

private theorem agree_up_to_degree.trans {n : ℕ} {p q u : PowerSeries R} (h : agree_up_to_degree n p q) (h' : agree_up_to_degree n q u) :
    agree_up_to_degree n p u := fun i hi => (h i hi).trans (h' i hi)

private theorem agree_up_to_degree.add {n : ℕ} {p p' q q' : PowerSeries R} (hp : agree_up_to_degree n p p') (hq : agree_up_to_degree n q q') :
    agree_up_to_degree n (p + q) (p' + q') := fun i hi => by simp [hp i hi, hq i hi]

private theorem agree_up_to_degree.sub_2 {n : ℕ} {p p' q q' : PowerSeries R} (hp : agree_up_to_degree n p p') (hq : agree_up_to_degree n q q') :
    agree_up_to_degree n (p - q) (p' - q') := fun i hi => by simp [hp i hi, hq i hi]

private theorem agree_up_to_degree.mul {n : ℕ} {p p' q q' : PowerSeries R} (hp : agree_up_to_degree n p p') (hq : agree_up_to_degree n q q') :
    agree_up_to_degree n (p * q) (p' * q') := fun i hi => by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_antidiagonal.mp hx
  rw [hp x.1 (by omega), hq x.2 (by omega)]

private theorem agree_up_to_degree.pow {n : ℕ} {p p' : PowerSeries R} (hp : agree_up_to_degree n p p') (k : ℕ) :
    agree_up_to_degree n (p ^ k) (p' ^ k) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hp

private theorem agree_up_to_degree.growth_bound_finset_sum {n : ℕ} {ι : Type} (L : Finset ι) {p p' : ι → PowerSeries R}
    (h : ∀ i ∈ L, agree_up_to_degree n (p i) (p' i)) : agree_up_to_degree n (∑ i ∈ L, p i) (∑ i ∈ L, p' i) := fun k hk => by
  rw [map_sum, map_sum]
  exact sum_congr rfl fun i hi => h i hi k hk

private theorem agree_up_to_degree.equiv_up_to_mul {n : ℕ} {p p' q q' : PowerSeries R} (hp0 : constantCoeff p = 0)
    (h_pos_log_nonneg_2 : constantCoeff p' = 0) (zero_character_bounded_denominator : constantCoeff q = 0) (h_res_eq_zero : constantCoeff q' = 0) (hp : agree_up_to_degree n p p')
    (hq : agree_up_to_degree n q q') : agree_up_to_degree (n + 1) (p * q) (p' * q') := fun i hi => by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_antidiagonal.mp hx
  rcases Nat.eq_zero_or_pos x.1 with h1 | h1
  · rw [h1, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hp0, h_pos_log_nonneg_2, zero_mul, zero_mul]
  rcases Nat.eq_zero_or_pos x.2 with h2 | h2
  · rw [h2, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, zero_character_bounded_denominator, h_res_eq_zero, mul_zero, mul_zero]
  rw [hp x.1 (by omega), hq x.2 (by omega)]

private theorem agree_up_to_degree.bounded_X_pow_mul {n e : ℕ} (he : 1 ≤ e) {p p' : PowerSeries R} (hp : agree_up_to_degree n p p') :
    agree_up_to_degree (n + 1) (X ^ e * p) (X ^ e * p') := fun i hi => by
  rw [coeff_X_pow_mul', coeff_X_pow_mul']
  split_ifs with h
  · exact hp _ (by omega)
  · rfl

theorem unique_fixed_point_zero_const (Ψ : PowerSeries R → PowerSeries R)
    (h0 : ∀ p, constantCoeff p = 0 → constantCoeff (Ψ p) = 0)
    (h : ∀ (n : ℕ) (p q : PowerSeries R), constantCoeff p = 0 → constantCoeff q = 0 →
      (∀ i < n, coeff i p = coeff i q) → ∀ i < n + 1, coeff i (Ψ p) = coeff i (Ψ q)) :
    ∃! p, constantCoeff p = 0 ∧ Ψ p = p := by
  set u : ℕ → PowerSeries R := fun k => Ψ^[k] 0 with hu
  have hsucc : ∀ k, u (k + 1) = Ψ (u k) := fun k => Function.iterate_succ_apply' Ψ k 0
  have hu0 : ∀ k, constantCoeff (u k) = 0 := by
    intro k
    induction k with
    | zero => simp [hu]
    | succ k ih => rw [hsucc]; exact h0 _ ih
  have reduce_polynomial_identity_to_S : ∀ k, agree_up_to_degree k (u (k + 1)) (u k) := by
    intro k
    induction k with
    | zero => exact fun _ hi => absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      have := h k _ _ (hu0 (k + 1)) (hu0 k) ih
      intro i hi
      rw [hsucc (k + 1), this i hi, ← hsucc k]
  have h_patch : ∀ k m, k ≤ m → agree_up_to_degree k (u m) (u k) := by
    intro k m final_assembly_result
    induction m, final_assembly_result using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m final_assembly_result ih => exact ((reduce_polynomial_identity_to_S m).mono final_assembly_result).trans ih
  set p := PowerSeries.mk fun i => coeff i (u (i + 1)) with hp
  have hpu : ∀ n, agree_up_to_degree n p (u n) := by
    intro n i hi
    rw [hp, coeff_mk]
    exact (h_patch (i + 1) n hi i (Nat.lt_succ_self i)).symm
  have hp0 : constantCoeff p = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hp, coeff_mk, coeff_zero_eq_constantCoeff_apply]
    exact hu0 1
  refine ⟨p, ⟨hp0, ?_⟩, ?_⟩
  · ext i
    rw [h i p (u i) hp0 (hu0 i) (hpu i) i (Nat.lt_succ_self i), ← hsucc, hp, coeff_mk]
  · rintro q ⟨zero_character_bounded_denominator, hq⟩
    have h_log_height_bound_14 : ∀ n, agree_up_to_degree n q p := by
      intro n
      induction n with
      | zero => exact fun _ hi => absurd hi (Nat.not_lt_zero _)
      | succ n ih =>
        have := h n q p zero_character_bounded_denominator hp0 ih
        intro i hi
        have hpf : Ψ p = p := by
          ext j
          rw [h j p (u j) hp0 (hu0 j) (hpu j) j (Nat.lt_succ_self j), ← hsucc, hp, coeff_mk]
        rw [← hq, ← hpf]
        exact this i hi
    ext i
    exact h_log_height_bound_14 (i + 1) i (Nat.lt_succ_self i)

def weierstrass_auxiliary_expr (a b : ℕ) (t : R) (Y : PowerSeries R) {ι : Type} (L : Finset ι) (c : ι → R) (e f g : ι → ℕ)
    (P : PowerSeries R) : PowerSeries R :=
  C t * ((Y ^ b - 1) - P * ∑ j ∈ range a, ((1 + P) ^ j - 1) -
    ∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i)

private theorem sum_one_plus_P_pow_const_zero {P : PowerSeries R} (hP : constantCoeff P = 0) (a : ℕ) :
    constantCoeff (∑ j ∈ range a, ((1 + P) ^ j - 1)) = 0 := by
  simp [hP]

theorem weierstrass_preparation_power_series_agreement (a b : ℕ) (t : R) {Y : PowerSeries R} (hY : constantCoeff Y = 1) {ι : Type}
    (L : Finset ι) (c : ι → R) (e f g : ι → ℕ) (he : ∀ i ∈ L, 1 ≤ e i) :
    ∃! P, constantCoeff P = 0 ∧ weierstrass_auxiliary_expr a b t Y L c e f g P = P := by
  have log_height_bound : ∀ (P : PowerSeries R), ∀ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i =
      X ^ e i * (C (c i) * Y ^ f i * (1 + P) ^ g i) := fun _ _ _ => by ring
  apply unique_fixed_point_zero_const
  · intro P hP
    have hsum : constantCoeff (∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i) = 0 := by
      rw [sum_congr rfl (log_height_bound P), map_sum]
      refine sum_eq_zero fun i hi => ?_
      rw [map_mul, map_pow, constantCoeff_X, zero_pow (by have := he i hi; omega), zero_mul]
    simp only [weierstrass_auxiliary_expr, map_mul, map_sub, hsum, map_pow, hY, hP, sum_one_plus_P_pow_const_zero hP]
    simp
  · intro n P Q hP hQ hPQ
    have hPQ' : agree_up_to_degree n P Q := hPQ
    have h1 : agree_up_to_degree n (1 + P) (1 + Q) := agree_up_to_degree.add (fun _ _ => rfl) hPQ'
    have hT : agree_up_to_degree n (∑ j ∈ range a, ((1 + P) ^ j - 1)) (∑ j ∈ range a, ((1 + Q) ^ j - 1)) :=
      agree_up_to_degree.growth_bound_finset_sum _ fun j _ => (h1.pow j).sub_2 fun _ _ => rfl
    have log_bound_2 : agree_up_to_degree (n + 1) (P * ∑ j ∈ range a, ((1 + P) ^ j - 1)) (Q * ∑ j ∈ range a, ((1 + Q) ^ j - 1)) :=
      agree_up_to_degree.equiv_up_to_mul hP hQ (sum_one_plus_P_pow_const_zero hP a) (sum_one_plus_P_pow_const_zero hQ a) hPQ' hT
    have hsum : agree_up_to_degree (n + 1) (∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + P) ^ g i)
        (∑ i ∈ L, C (c i) * X ^ e i * Y ^ f i * (1 + Q) ^ g i) := by
      rw [sum_congr rfl (log_height_bound P), sum_congr rfl (log_height_bound Q)]
      exact agree_up_to_degree.growth_bound_finset_sum _ fun i hi =>
        agree_up_to_degree.bounded_X_pow_mul (he i hi) (agree_up_to_degree.mul (fun _ _ => rfl) (h1.pow _))
    have cubic_diophantine_bound_for_helper_fn : agree_up_to_degree (n + 1) (weierstrass_auxiliary_expr a b t Y L c e f g P) (weierstrass_auxiliary_expr a b t Y L c e f g Q) :=
      agree_up_to_degree.mul (fun _ _ => rfl) (agree_up_to_degree.sub_2 (agree_up_to_degree.sub_2 (fun _ _ => rfl) log_bound_2) hsum)
    exact cubic_diophantine_bound_for_helper_fn

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.power_series_agreement
