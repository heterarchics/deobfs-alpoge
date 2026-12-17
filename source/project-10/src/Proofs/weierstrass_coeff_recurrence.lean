module

public import Proofs.hecke_period_lattice

public section

namespace valuation_height_bounds_4

open Real

private lemma sqrt_pow_eq_pow_sqrt (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : √(x ^ k) = √x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih, pow_succ]

private lemma coefficient_recurrence_prime_power {W : WeierstrassCurve ℤ} {a : ℕ → ℤ} (h : hecke_recurrence W a)
    {p m : ℕ} (hp : p.Prime) (k : ℕ) :
    a (p ^ (k + 2) * m) =
      hasse_count W p * a (p ^ (k + 1) * m) - bad_reduction_indicator W p * p * a (p ^ k * m) := by
  have hrec := h.2.2 p (p ^ (k + 1) * m) hp
  have hd : p ∣ p ^ (k + 1) * m := Dvd.dvd.mul_right (dvd_pow_self p (Nat.succ_ne_zero k)) m
  simp only [hd, ↓reduceIte] at hrec
  have e1 : p * (p ^ (k + 1) * m) = p ^ (k + 2) * m := by ring
  have e2 : p ^ (k + 1) * m / p = p ^ k * m := by
    rw [pow_succ, mul_comm (p ^ k) p, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  rw [e1, e2] at hrec
  exact hrec

private lemma coefficient_multiplicative_coprime {W : WeierstrassCurve ℤ} {a : ℕ → ℤ} (h : hecke_recurrence W a)
    {p m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) : a (p * m) = hasse_count W p * a m := by
  have hrec := h.2.2 p m hp
  simp only [hm, ↓reduceIte, sub_zero] at hrec
  exact hrec

private lemma coefficient_at_prime {W : WeierstrassCurve ℤ} {a : ℕ → ℤ} (h : hecke_recurrence W a)
    {p : ℕ} (hp : p.Prime) : a p = hasse_count W p := by
  have := coefficient_multiplicative_coprime h hp (m := 1) hp.not_dvd_one
  rw [mul_one, h.2.1, mul_one] at this
  exact this

private lemma coefficient_multiplicative_prime_power {W : WeierstrassCurve ℤ} {a : ℕ → ℤ}
    (h : hecke_recurrence W a) {p m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (k : ℕ) :
    a (p ^ k * m) = a (p ^ k) * a m := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [h.2.1]
    | 1, _ => rw [pow_one, coefficient_multiplicative_coprime h hp hm, coefficient_at_prime h hp]
    | k + 2, ih =>
      have h1 := coefficient_recurrence_prime_power h hp (m := 1) k
      simp only [mul_one] at h1
      rw [coefficient_recurrence_prime_power h hp k, ih (k + 1) (by omega), ih k (by omega), h1]
      ring

private lemma coeff_at_prime_power_eq_alpha_pow {W : WeierstrassCurve ℤ} {a : ℕ → ℤ} (h : hecke_recurrence W a)
    {p : ℕ} (hp : p.Prime) (ht_result : bad_reduction_indicator W p = 0) (k : ℕ) :
    a (p ^ k) = hasse_count W p ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [h.2.1]
    | 1, _ => rw [pow_one, pow_one, coefficient_at_prime h hp]
    | k + 2, ih =>
      have h1 := coefficient_recurrence_prime_power h hp (m := 1) k
      simp only [mul_one, ht_result, zero_mul, sub_zero] at h1
      rw [h1, ih (k + 1) (by omega)]
      ring

private lemma lucas_sequence_quadratic_identity (u : ℕ → ℤ) (t p : ℤ) (h0 : u 0 = 1) (h1 : u 1 = t)
    (hs : ∀ k, u (k + 2) = t * u (k + 1) - p * u k) (k : ℕ) :
    u (k + 1) ^ 2 - t * u (k + 1) * u k + p * u k ^ 2 = p ^ (k + 1) := by
  induction k with
  | zero => simp [h0, h1]; ring
  | succ k ih =>
    rw [hs k]
    linear_combination p * ih

private lemma lucas_sequence_growth_bound (u : ℕ → ℤ) (t : ℤ) (p : ℕ) (ht : t ^ 2 ≤ 4 * p) (h0 : u 0 = 1)
    (h1 : u 1 = t) (hs : ∀ k, u (k + 2) = t * u (k + 1) - p * u k) (k : ℕ) :
    |(u k : ℝ)| ≤ (k + 1) * √(p : ℝ) ^ k := by
  set s := √(p : ℝ)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg p)
  have log_bound_4 : (t : ℝ) ^ 2 ≤ 4 * p := by exact_mod_cast ht
  have abs_t_le_two_s : |(t : ℝ)| ≤ 2 * s := by
    have : (t : ℝ) ^ 2 ≤ (2 * s) ^ 2 := by rw [mul_pow, hss]; linarith
    have := sq_le_sq.mp this
    rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * s)] at this
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have hE := lucas_sequence_quadratic_identity u t p h0 h1 hs k
    have h_taylor_eq : (u (k + 1) : ℝ) ^ 2 - t * u (k + 1) * u k + p * (u k : ℝ) ^ 2 =
        (p : ℝ) ^ (k + 1) := by exact_mod_cast hE
    set x : ℝ := (u (k + 1) : ℝ)
    set y : ℝ := (u k : ℝ)
    have hsq : (2 * x - t * y) ^ 2 ≤ (2 * s ^ (k + 1)) ^ 2 := by
      have hpk : (s ^ (k + 1)) ^ 2 = (p : ℝ) ^ (k + 1) := by rw [← pow_mul, mul_comm, pow_mul, hss]
      have : (2 * x - t * y) ^ 2 = 4 * (p : ℝ) ^ (k + 1) - (4 * p - t ^ 2) * y ^ 2 := by
        rw [← h_taylor_eq]; ring
      rw [this, mul_pow, hpk]
      nlinarith [sq_nonneg y]
    have h2 : |2 * x - t * y| ≤ 2 * s ^ (k + 1) := by
      have := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * s ^ (k + 1))] at this
    have h4 : |(t : ℝ) * y| ≤ 2 * s * ((k + 1) * s ^ k) := by
      rw [abs_mul]; exact mul_le_mul abs_t_le_two_s ih (abs_nonneg _) (by positivity)
    obtain ⟨h_pow_ne_zero, radius_bound_3⟩ := abs_le.mp h2
    obtain ⟨h_inv_bound, height_upper_bound⟩ := abs_le.mp h4
    have house_pow_le_pow_house : s ^ (k + 1) = s * s ^ k := by rw [pow_succ, mul_comm]
    rw [abs_le]
    push_cast
    constructor <;> nlinarith [house_pow_le_pow_house]

private lemma coeff_at_prime_power_growth_bound (hH : hasse_bound_local) {W : WeierstrassCurve ℤ} {a : ℕ → ℤ}
    (h : hecke_recurrence W a) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    |(a (p ^ k) : ℝ)| ≤ (k + 1) * √(p : ℝ) ^ k := by
  by_cases hd : (p : ℤ) ∣ W.Δ
  · have ht_result : bad_reduction_indicator W p = 0 := by simp [bad_reduction_indicator, hd]
    have ht := (hH W p hp).2 hd
    have height_eq_one_when_in_ring : |(hasse_count W p : ℝ)| ≤ 1 := by
      have : (hasse_count W p : ℝ) ^ 2 ≤ 1 ^ 2 := by
        have : hasse_count W p ^ 2 ≤ 1 := by rw [ht]; split_ifs <;> norm_num
        exact_mod_cast (by simpa using this)
      simpa using sq_le_sq.mp this
    rw [coeff_at_prime_power_eq_alpha_pow h hp ht_result k, Int.cast_pow, abs_pow]
    have hs1 : 1 ≤ √(p : ℝ) := by
      rw [Real.one_le_sqrt]; exact_mod_cast hp.one_lt.le
    calc |(hasse_count W p : ℝ)| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) height_eq_one_when_in_ring
      _ ≤ (k + 1) * √(p : ℝ) ^ k := by
        have : 1 ≤ √(p : ℝ) ^ k := one_le_pow₀ hs1
        nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · have cone_satisfaction : bad_reduction_indicator W p = 1 := by simp [bad_reduction_indicator, hd]
    have ht := (hH W p hp).1 hd
    refine lucas_sequence_growth_bound (fun k => a (p ^ k)) (hasse_count W p) p ht (by simp [h.2.1])
      (by simp [coefficient_at_prime h hp]) (fun k => ?_) k
    have h1 := coefficient_recurrence_prime_power h hp (m := 1) k
    simp only [mul_one, cone_satisfaction, one_mul] at h1
    exact h1

theorem local_hasse_bound_implies_global_coefficient : local_implies_global_coefficient := by
  intro hH W a h n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · simp [h.1]
      · simp [h.2.1]
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    set p := n.minFac
    obtain ⟨e, m, pm_intertwining, hnm⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.one_lt.ne'
    have hm0 : m ≠ 0 := by rintro rfl; simp at hnm; omega
    have he : e ≠ 0 := by
      rintro rfl
      have hpn : p ∣ n := Nat.minFac_dvd n
      rw [hnm, pow_zero, one_mul] at hpn
      exact pm_intertwining hpn
    have hmn : m < n := by
      rw [hnm]
      have : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow he p)
      have : 0 < m := Nat.pos_of_ne_zero hm0
      nlinarith
    have hcop : Nat.Coprime (p ^ e) m :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 pm_intertwining)
    have log_height_division_bound : (p ^ e * m).divisors.card = (e + 1) * m.divisors.card := by
      rw [Nat.Coprime.card_divisors_mul hcop, ← ArithmeticFunction.sigma_zero_apply,
        ArithmeticFunction.sigma_zero_apply_prime_pow hp]
    rw [hnm, coefficient_multiplicative_prime_power h hp pm_intertwining e, log_height_division_bound, Int.cast_mul, abs_mul]
    have hsq : √((p ^ e * m : ℕ) : ℝ) = √(p : ℝ) ^ e * √(m : ℝ) := by
      push_cast
      rw [Real.sqrt_mul (by positivity), sqrt_pow_eq_pow_sqrt _ (Nat.cast_nonneg p)]
    rw [hsq]
    have h1 := coeff_at_prime_power_growth_bound hH h hp e
    have h2 := ih m hmn
    calc |(a (p ^ e) : ℝ)| * |(a m : ℝ)|
        ≤ ((e + 1) * √(p : ℝ) ^ e) * (m.divisors.card * √(m : ℝ)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (((e + 1) * m.divisors.card : ℕ) : ℝ) * (√(p : ℝ) ^ e * √(m : ℝ)) := by
          push_cast; ring

end valuation_height_bounds_4
