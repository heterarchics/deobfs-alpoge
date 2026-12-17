module

public import Proofs.bounded_coefficient_polynomial

@[expose] public section

namespace valuation_height_bounds_4

private lemma pythagorean_prime_divisibility {p x y : ℤ} (hp : Prime p)
    (hN : x ^ 2 + y ^ 2 = p ^ 2) (hy : p ∣ y) : ∃ k l : ℤ, x = p * k ∧ y = p * l ∧ k ^ 2 + l ^ 2 = 1 := by
  have hx2 : p ∣ x ^ 2 := by
    have : x ^ 2 = p ^ 2 - y ^ 2 := by linear_combination hN
    rw [this]
    exact dvd_sub (dvd_pow_self p two_ne_zero) (dvd_pow hy two_ne_zero)
  obtain ⟨k, hk⟩ := hp.dvd_of_dvd_pow hx2
  obtain ⟨l, hl⟩ := hy
  refine ⟨k, l, hk, hl, ?_⟩
  have hp0 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  apply mul_left_cancel₀ hp0
  rw [hk, hl] at hN
  linear_combination hN

private lemma eisenstein_prime_divisibility {p x y : ℤ} (hp : Prime p)
    (hN : x ^ 2 - x * y + y ^ 2 = p ^ 2) (hy : p ∣ y) :
    ∃ k l : ℤ, x = p * k ∧ y = p * l ∧ k ^ 2 - k * l + l ^ 2 = 1 := by
  have hx2 : p ∣ x ^ 2 := by
    have : x ^ 2 = p ^ 2 + x * y - y ^ 2 := by linear_combination hN
    rw [this]
    exact dvd_sub (dvd_add (dvd_pow_self p two_ne_zero) (dvd_mul_of_dvd_right hy x))
      (dvd_pow hy two_ne_zero)
  obtain ⟨k, hk⟩ := hp.dvd_of_dvd_pow hx2
  obtain ⟨l, hl⟩ := hy
  refine ⟨k, l, hk, hl, ?_⟩
  have hp0 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  apply mul_left_cancel₀ hp0
  rw [hk, hl] at hN
  linear_combination hN

private lemma gaussian_unit_fourth_power {K : Type} [Field K] {θ : K} (hθ : θ ^ 2 + 1 = 0)
    {k l : ℤ} (h : k ^ 2 + l ^ 2 = 1) : ((k : K) + l * θ) ^ 4 = 1 := by
  have from_membership : -1 ≤ k := by nlinarith [sq_nonneg l]
  have transfer_prop_a : k ≤ 1 := by nlinarith [sq_nonneg l]
  have l_ne_one : -1 ≤ l := by nlinarith [sq_nonneg k]
  have linear_le_tower : l ≤ 1 := by nlinarith [sq_nonneg k]
  interval_cases k <;> interval_cases l <;>
    first
    | (norm_num at h; done)
    | (push_cast; linear_combination)
    | (push_cast; linear_combination (θ ^ 2 - 1) * hθ)

private lemma eisenstein_unit_sixth_power {K : Type} [Field K] {θ : K} (hθ : θ ^ 2 + θ + 1 = 0)
    {k l : ℤ} (h : k ^ 2 - k * l + l ^ 2 = 1) : ((k : K) + l * θ) ^ 6 = 1 := by
  have from_membership : -1 ≤ k := by nlinarith [sq_nonneg (2 * l - k), sq_nonneg (2 * k - l)]
  have transfer_prop_a : k ≤ 1 := by nlinarith [sq_nonneg (2 * l - k), sq_nonneg (2 * k - l)]
  have l_ne_one : -1 ≤ l := by nlinarith [sq_nonneg (2 * l - k), sq_nonneg (2 * k - l)]
  have linear_le_tower : l ≤ 1 := by nlinarith [sq_nonneg (2 * l - k), sq_nonneg (2 * k - l)]
  interval_cases k <;> interval_cases l <;>
    first
    | (norm_num at h; done)
    | (push_cast; linear_combination)
    | (push_cast; linear_combination (θ ^ 4 - θ ^ 3 + θ - 1) * hθ)
    | (push_cast; linear_combination (θ ^ 4 + 5 * θ ^ 3 + 9 * θ ^ 2 + 6 * θ) * hθ)

private lemma field_power_ratio_identity_valuation_height_bounds_5 {K : Type} [Field K] {z map_to_V w u u' P Q : K} {n : ℕ}
    (hz : z * map_to_V = P) (hP : P ≠ 0) (hu : u * Q = z ^ n) (hu' : u' * Q = w ^ n)
    (hQ : Q ^ 2 = P ^ n) (h : map_to_V ^ n * w ^ n = P ^ n ∨ z ^ n * w ^ n = P ^ n) :
    u' = u ∨ u' * u = 1 := by
  have h_find_spec : P ^ n ≠ 0 := pow_ne_zero n hP
  have h_log_height_nonneg : Q ≠ 0 := by
    rintro rfl
    exact h_find_spec (by rw [← hQ]; ring)
  rcases h with h | h
  · left
    have hzb : map_to_V ≠ 0 := by
      rintro rfl
      exact hP (by rw [← hz]; ring)
    apply mul_right_cancel₀ (mul_ne_zero h_log_height_nonneg (pow_ne_zero n hzb))
    calc u' * (Q * map_to_V ^ n) = map_to_V ^ n * w ^ n := by rw [← hu']; ring
      _ = (z * map_to_V) ^ n := by rw [h, hz]
      _ = u * (Q * map_to_V ^ n) := by rw [mul_pow, ← hu];    ring
  · right
    apply mul_right_cancel₀ (pow_ne_zero 2 h_log_height_nonneg)
    calc u' * u * Q ^ 2 = z ^ n * w ^ n := by rw [← hu, ← hu']; ring
      _ = 1 * Q ^ 2 := by rw [h, hQ, one_mul]

private lemma gaussian_sum_of_squares_product {K : Type} [Field K] {p : ℕ} (hp : p.Prime) {θ : K}
    (hθ : θ ^ 2 + 1 = 0) {a b c d : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hcd : c ^ 2 + d ^ 2 = p) :
    ((a : K) - b * θ) ^ 4 * ((c : K) + d * θ) ^ 4 = (p : K) ^ 4 ∨
      ((a : K) + b * θ) ^ 4 * ((c : K) + d * θ) ^ 4 = (p : K) ^ 4 := by
  have prime_int_p : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h_le_y_prime : (a * d - b * c) * (a * d + b * c) = p * (d ^ 2 - b ^ 2) := by
    linear_combination d ^ 2 * hab - b ^ 2 * hcd
  rcases prime_int_p.dvd_or_dvd (h_le_y_prime ▸ dvd_mul_right (p : ℤ) _) with h | h
  · left
    have hN : (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = (p : ℤ) ^ 2 := by
      linear_combination (c ^ 2 + d ^ 2) * hab + (p : ℤ) * hcd
    obtain ⟨k, l, hk, hl, exists_compatible_beta⟩ := pythagorean_prime_divisibility prime_int_p hN h
    have e : ((a : K) - b * θ) * ((c : K) + d * θ) = (p : K) * ((k : K) + l * θ) := by
      have hk' : ((a * c + b * d : ℤ) : K) = ((p * k : ℤ) : K) := by rw [hk]
      have hl' : ((a * d - b * c : ℤ) : K) = ((p * l : ℤ) : K) := by rw [hl]
      push_cast at hk' hl'
      linear_combination (-(b : K) * d) * hθ + hk' + θ * hl'
    rw [← mul_pow, e, mul_pow, gaussian_unit_fourth_power hθ exists_compatible_beta, mul_one]
  · right
    have hN : (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 = (p : ℤ) ^ 2 := by
      linear_combination (c ^ 2 + d ^ 2) * hab + (p : ℤ) * hcd
    obtain ⟨k, l, hk, hl, exists_compatible_beta⟩ := pythagorean_prime_divisibility prime_int_p hN h
    have e : ((a : K) + b * θ) * ((c : K) + d * θ) = (p : K) * ((k : K) + l * θ) := by
      have hk' : ((a * c - b * d : ℤ) : K) = ((p * k : ℤ) : K) := by rw [hk]
      have hl' : ((a * d + b * c : ℤ) : K) = ((p * l : ℤ) : K) := by rw [hl]
      push_cast at hk' hl'
      linear_combination ((b : K) * d) * hθ + hk' + θ * hl'
    rw [← mul_pow, e, mul_pow, gaussian_unit_fourth_power hθ exists_compatible_beta, mul_one]

private lemma eisenstein_sum_product {K : Type} [Field K] {p : ℕ} (hp : p.Prime) {θ : K}
    (hθ : θ ^ 2 + θ + 1 = 0) {a b c d : ℤ} (hab : a ^ 2 - a * b + b ^ 2 = p)
    (hcd : c ^ 2 - c * d + d ^ 2 = p) :
    ((a : K) - b - b * θ) ^ 6 * ((c : K) + d * θ) ^ 6 = (p : K) ^ 6 ∨
      ((a : K) + b * θ) ^ 6 * ((c : K) + d * θ) ^ 6 = (p : K) ^ 6 := by
  have prime_int_p : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h_le_y_prime : (a * d - b * c) * (a * d + b * c - b * d) = p * (d ^ 2 - b ^ 2) := by
    linear_combination d ^ 2 * hab - b ^ 2 * hcd
  rcases prime_int_p.dvd_or_dvd (h_le_y_prime ▸ dvd_mul_right (p : ℤ) _) with h | h
  · left
    have hN : (a * c - b * c + b * d) ^ 2 - (a * c - b * c + b * d) * (a * d - b * c) +
        (a * d - b * c) ^ 2 = (p : ℤ) ^ 2 := by
      linear_combination (c ^ 2 - c * d + d ^ 2) * hab + (p : ℤ) * hcd
    obtain ⟨k, l, hk, hl, exists_compatible_beta⟩ := eisenstein_prime_divisibility prime_int_p hN h
    have e : ((a : K) - b - b * θ) * ((c : K) + d * θ) = (p : K) * ((k : K) + l * θ) := by
      have hk' : ((a * c - b * c + b * d : ℤ) : K) = ((p * k : ℤ) : K) := by rw [hk]
      have hl' : ((a * d - b * c : ℤ) : K) = ((p * l : ℤ) : K) := by rw [hl]
      push_cast at hk' hl'
      linear_combination (-(b : K) * d) * hθ + hk' + θ * hl'
    rw [← mul_pow, e, mul_pow, eisenstein_unit_sixth_power hθ exists_compatible_beta, mul_one]
  · right
    have hN : (a * c - b * d) ^ 2 - (a * c - b * d) * (a * d + b * c - b * d) +
        (a * d + b * c - b * d) ^ 2 = (p : ℤ) ^ 2 := by
      linear_combination (c ^ 2 - c * d + d ^ 2) * hab + (p : ℤ) * hcd
    obtain ⟨k, l, hk, hl, exists_compatible_beta⟩ := eisenstein_prime_divisibility prime_int_p hN h
    have e : ((a : K) + b * θ) * ((c : K) + d * θ) = (p : K) * ((k : K) + l * θ) := by
      have hk' : ((a * c - b * d : ℤ) : K) = ((p * k : ℤ) : K) := by rw [hk]
      have hl' : ((a * d + b * c - b * d : ℤ) : K) = ((p * l : ℤ) : K) := by rw [hl]
      push_cast at hk' hl'
      linear_combination ((b : K) * d) * hθ + hk' + θ * hl'
    rw [← mul_pow, e, mul_pow, eisenstein_unit_sixth_power hθ exists_compatible_beta, mul_one]

theorem uniqueness_mod_p_result : uniqueness_mod_p_valuation_height_bounds_5 := by
  intro K _ _ p j₀ u u' hp hu hu'
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rcases hu with ⟨a, b, θ, ⟨hj, hθ, hab, hu⟩ | ⟨hj, hθ, hab, hu⟩⟩ <;>
    rcases hu' with ⟨c, d, θ', ⟨hj', h_theta_3, hcd, hu'⟩ | ⟨hj', h_theta_3, hcd, hu'⟩⟩ <;>
    try (exfalso; omega)
  · obtain ⟨d₁, h_d1_exists, hw⟩ : ∃ d₁ : ℤ, c ^ 2 + d₁ ^ 2 = p ∧ (c : K) + d * θ' = c + d₁ * θ := by
      have : (θ' - θ) * (θ' + θ) = 0 := by linear_combination h_theta_3 - hθ
      rcases mul_eq_zero.mp this with h | h
      · exact ⟨d, hcd, by rw [sub_eq_zero.mp h]⟩
      · refine ⟨-d, by linear_combination hcd, ?_⟩
        push_cast
        linear_combination d * h
    rw [hw] at hu'
    have hz : ((a : K) + b * θ) * ((a : K) - b * θ) = p := by
      have hab' : ((a : K)) ^ 2 + (b : K) ^ 2 = p := by exact_mod_cast hab
      linear_combination hab' - (b : K) ^ 2 * hθ
    refine field_power_ratio_identity_valuation_height_bounds_5 hz hp0 hu hu' (by ring) ?_
    exact gaussian_sum_of_squares_product hp hθ hab h_d1_exists
  · obtain ⟨c₁, d₁, h_d1_exists, hw⟩ : ∃ c₁ d₁ : ℤ, c₁ ^ 2 - c₁ * d₁ + d₁ ^ 2 = p ∧
        (c : K) + d * θ' = c₁ + d₁ * θ := by
      have : (θ' - θ) * (θ' + θ + 1) = 0 := by linear_combination h_theta_3 - hθ
      rcases mul_eq_zero.mp this with h | h
      · exact ⟨c, d, hcd, by rw [sub_eq_zero.mp h]⟩
      · refine ⟨c - d, -d, by linear_combination hcd, ?_⟩
        push_cast
        linear_combination d * h
    rw [hw] at hu'
    have hz : ((a : K) + b * θ) * ((a : K) - b - b * θ) = p := by
      have hab' : (a : K) ^ 2 - a * b + (b : K) ^ 2 = p := by exact_mod_cast hab
      linear_combination hab' - (b : K) ^ 2 * hθ
    refine field_power_ratio_identity_valuation_height_bounds_5 hz hp0 hu hu' (by ring) ?_
    exact eisenstein_sum_product hp hθ hab h_d1_exists

end valuation_height_bounds_4
