module
public import Proofs.weierstrass_conductor_divisibility

@[expose] public section

namespace valuation_height_bounds_4

open valuation_height_bounds_4.weierstrass_curve_modular_arithmetic WeierstrassCurve

private lemma padic2_even_or_odd (x : ℤ_[2]) : Even x ∨ Odd x := by
  have h := PadicInt.sub_zmodRepr_mem x
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
  obtain ⟨k, hk⟩ := h
  have hlt : x.zmodRepr < 2 := PadicInt.zmodRepr_lt_p x
  interval_cases x.zmodRepr
  · exact Or.inl ⟨k, by push_cast at hk; linear_combination hk⟩
  · exact Or.inr ⟨k, by push_cast at hk; linear_combination hk⟩

private lemma odd_not_divisible_by_two {x : ℤ_[2]} (hx : Odd x) : ¬ (2 : ℤ_[2]) ∣ x := by
  obtain ⟨k, rfl⟩ := hx
  intro h
  have hp : Prime (2 : ℤ_[2]) := by simpa using PadicInt.prime_p (p := 2)
  exact hp.not_isUnit (isUnit_of_dvd_one ((dvd_add_right (dvd_mul_right 2 k)).1 h))

private lemma padic2_divisibility_shift (k : ℕ) (x : ℤ_[2]) :
    (2 : ℤ_[2]) ^ (k + 1) ∣ 2 ^ k * x ↔ 2 ∣ x := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero k two_ne_zero)]

private lemma padic2_not_div_by_32 {x u : ℤ_[2]} {e : ℕ} (he : e < 5) (hu : Odd u)
    (hx : x = 2 ^ e * u) : ¬ (2 : ℤ_[2]) ^ 5 ∣ x := fun h ↦
  odd_not_divisible_by_two hu ((padic2_divisibility_shift e u).1 (hx ▸ (pow_dvd_pow 2 he).trans h))

private lemma padic2_discriminant_not_div_32 (i : ℕ) {α β T Z w : ℤ_[2]} (hβ : Odd β) (hw : Odd w)
    (hrel : w = (α ^ 2 + 2 * β) * Z - T ^ 2) :
    ¬ (2 : ℤ_[2]) ^ 5 ∣ -(α ^ 2 + 2 * β) ^ 2 * w - 32 * 2 ^ i * T ^ 3 -
      108 * (2 ^ i) ^ 2 * Z ^ 2 + 36 * (α ^ 2 + 2 * β) * 2 ^ i * T * Z := by
  rcases padic2_even_or_odd α with ⟨a, rfl⟩ | hα
  swap
  · have hu : Odd (-((α ^ 2 + 2 * β) ^ 2 * w) + 2 * (-16 * 2 ^ i * T ^ 3 -
        54 * (2 ^ i) ^ 2 * Z ^ 2 + 18 * (α ^ 2 + 2 * β) * 2 ^ i * T * Z)) :=
      ((hα.pow.add_even (even_two_mul β)).pow.mul hw).neg.add_even (even_two_mul _)
    exact padic2_not_div_by_32 (e := 0) (by norm_num) hu (by ring)
  have hB : Odd (2 * a ^ 2 + β) := (even_two_mul _).add_odd hβ
  rcases i with _ | i
  · rcases padic2_even_or_odd T with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact (odd_not_divisible_by_two hw ⟨(2 * a ^ 2 + β) * Z - 2 * t ^ 2, by rw [hrel]; ring⟩).elim
    rcases padic2_even_or_odd Z with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · have hu : Odd (-((2 * a ^ 2 + β) ^ 2 * w) + 2 * (-4 * (2 * t + 1) ^ 3 - 54 * z ^ 2 +
          18 * (2 * a ^ 2 + β) * (2 * t + 1) * z)) :=
        (hB.pow.mul hw).neg.add_even (even_two_mul _)
      exact padic2_not_div_by_32 (e := 2) (by norm_num) hu (by ring)
    · obtain ⟨b, hb⟩ := hB
      obtain rfl : β = 2 * b + 1 - 2 * a ^ 2 := by linear_combination hb
      subst hrel
      refine padic2_not_div_by_32 (e := 3) (by norm_num) (odd_two_mul_add_one
        (-8 * b ^ 3 * z - 4 * b ^ 3 + 4 * b ^ 2 * t ^ 2 + 4 * b ^ 2 * t - 12 * b ^ 2 * z -
          5 * b ^ 2 + 4 * b * t ^ 2 + 36 * b * t * z + 22 * b * t + 12 * b * z + 7 * b -
          16 * t ^ 3 - 23 * t ^ 2 + 18 * t * z - 2 * t - 27 * z ^ 2 - 19 * z - 5)) ?_
      ring
  · have hu : Odd (-((2 * a ^ 2 + β) ^ 2 * w) + 2 * (-8 * 2 ^ i * T ^ 3 -
        54 * (2 ^ i) ^ 2 * Z ^ 2 + 18 * (2 * a ^ 2 + β) * 2 ^ i * T * Z)) :=
      (hB.pow.mul hw).neg.add_even (even_two_mul _)
    exact padic2_not_div_by_32 (e := 2) (by norm_num) hu (by ring)

theorem alias_padic2_result : b8_divisibility_implies_even_n_congruence := by
  intro z_sub_x_ne_zero n hn hn1 W hW hΔ
  obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i + 2 := by
    obtain ⟨r, rfl⟩ := hn
    exact ⟨r - 1, by omega⟩
  obtain ⟨hst, h_subsolution⟩ := hW
  obtain ⟨⟨w, h_scaled_degree_bound⟩, hw⟩ := z_sub_x_ne_zero 2 W _ hn1 hst h_subsolution
  obtain ⟨⟨⟨α, h1⟩, ⟨β, h2⟩, ⟨γ, h3⟩, ⟨δ, h4⟩, ⟨ε, reduction_coordinate_height_dichotomy⟩⟩, h2'⟩ := hst
  rw [show (2 * i + 2 + 4) / 2 = i + 3 by omega] at h3
  rw [show (2 * i + 2 + 5) / 2 = i + 3 by omega] at h4
  simp only [Nat.cast_ofNat, pow_one] at h1 h2 h2' h3 h4 reduction_coordinate_height_dichotomy h_scaled_degree_bound hw hΔ
  have hβ : Odd β := by
    refine (padic2_even_or_odd β).resolve_left fun h ↦ h2' ?_
    rw [h2, pow_two]
    exact mul_dvd_mul_left 2 (even_iff_two_dvd.1 h)
  have hw' : Odd w := by
    refine (padic2_even_or_odd w).resolve_left fun h ↦ hw ?_
    rw [h_scaled_degree_bound, show 2 * i + 2 + 5 = 2 * i + 2 + 4 + 1 by omega, padic2_divisibility_shift]
    exact even_iff_two_dvd.1 h
  have hrel : w = (α ^ 2 + 2 * β) * (γ ^ 2 + 2 * ε) - (δ + α * γ) ^ 2 := by
    have h := W.b_relation
    rw [h_scaled_degree_bound] at h
    simp only [b₂, b₄, b₆, h1, h2, h3, h4, reduction_coordinate_height_dichotomy] at h
    have h' : (2 : ℤ_[2]) ^ (2 * i + 8) *
        (w - ((α ^ 2 + 2 * β) * (γ ^ 2 + 2 * ε) - (δ + α * γ) ^ 2)) = 0 := by
      linear_combination h
    linear_combination (mul_eq_zero.1 h').resolve_left (pow_ne_zero _ two_ne_zero)
  rw [show 2 * i + 2 + 13 = 2 * i + 10 + 5 by omega, pow_add] at hΔ
  refine padic2_discriminant_not_div_32 i hβ hw' hrel
    ((mul_dvd_mul_iff_left (pow_ne_zero (2 * i + 10) two_ne_zero)).1 ?_)
  convert hΔ using 1
  rw [Δ, h_scaled_degree_bound]
  simp only [b₂, b₄, b₆, h1, h2, h3, h4, reduction_coordinate_height_dichotomy]
  ring

end valuation_height_bounds_4
