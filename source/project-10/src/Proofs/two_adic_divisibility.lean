module
public import Proofs.weierstrass_conductor_divisibility

@[expose] public section

namespace valuation_height_bounds_4

open valuation_height_bounds_4.weierstrass_curve_modular_arithmetic WeierstrassCurve

private lemma two_adic_unit_product {a b : ℤ_[2]} (ha : ¬ 2 ∣ a) (hb : ¬ 2 ∣ b) : ¬ 2 ∣ a * b :=
  fun h ↦ ((PadicInt.prime_p (p := 2)).dvd_or_dvd (by exact_mod_cast h)).elim
    (fun h ↦ ha (by exact_mod_cast h)) (fun h ↦ hb (by exact_mod_cast h))

private lemma two_adic_unit_plus_even {a : ℤ_[2]} (ha : ¬ 2 ∣ a) (r : ℤ_[2]) :
    ¬ 2 ∣ a + 2 * r :=
  fun h ↦ ha ((dvd_add_left (dvd_mul_right 2 r)).1 h)

private lemma two_adic_valuation_lt_not_div {x u : ℤ_[2]} {e N : ℕ} (hx : x = 2 ^ e * u) (hu : ¬ 2 ∣ u)
    (he : e < N) : ¬ (2 : ℤ_[2]) ^ N ∣ x := by
  intro h
  have h' := (pow_dvd_pow 2 he).trans h
  rw [hx, pow_succ] at h'
  exact hu ((mul_dvd_mul_iff_left (pow_ne_zero e two_ne_zero)).1 h')

private lemma two_adic_diophantine_factorization (s t c w : ℤ_[2]) (j : ℕ) (hc : ¬ 2 ∣ c) (hw : ¬ 2 ∣ w)
    (hst : ¬ 2 ∣ s ∨ ∃ s' t', s = 2 * s' ∧ t = 2 * t' ∧ ¬ 2 ∣ s') :
    ∃ e u, e ≤ 7 ∧ ¬ 2 ∣ u ∧ -32 * s ^ 2 * w - 64 * 2 ^ (j + 2) * t ^ 3 -
      27 * (2 ^ (j + 2)) ^ 2 * c ^ 2 + 72 * 2 ^ (j + 2) * s * t * c = 2 ^ e * u := by
  have hcc := two_adic_unit_product hc hc
  rcases hst with hs | ⟨s', t', rfl, rfl, hs⟩
  · rcases j with _ | j
    · exact ⟨4, c * c + 2 * (-14 * c ^ 2 - s ^ 2 * w - 8 * t ^ 3 + 9 * s * t * c), by norm_num,
        two_adic_unit_plus_even hcc _, by ring⟩
    · exact ⟨5, s * s * w + 2 * (-(s ^ 2 * w) - 8 * 2 ^ j * t ^ 3 - 27 * (2 ^ j) ^ 2 * c ^ 2 +
        9 * 2 ^ j * s * t * c), by norm_num,
        two_adic_unit_plus_even (two_adic_unit_product (two_adic_unit_product hs hs) hw) _, by ring⟩
  · rcases j with _ | _ | j
    · exact ⟨4, c * c + 2 * (-14 * c ^ 2 - 4 * s' ^ 2 * w - 64 * t' ^ 3 + 36 * s' * t' * c),
        by norm_num, two_adic_unit_plus_even hcc _, by ring⟩
    · exact ⟨6, c * c + 2 * (-14 * c ^ 2 - s' ^ 2 * w - 32 * t' ^ 3 + 18 * s' * t' * c),
        by norm_num, two_adic_unit_plus_even hcc _, by ring⟩
    · exact ⟨7, s' * s' * w + 2 * (-(s' ^ 2 * w) - 32 * 2 ^ j * t' ^ 3 -
        27 * (2 ^ j) ^ 2 * c ^ 2 + 18 * 2 ^ j * s' * t' * c), by norm_num,
        two_adic_unit_plus_even (two_adic_unit_product (two_adic_unit_product hs hs) hw) _, by ring⟩

theorem b8_implies_p2_odd_inductive : implication_b8_to_p2_odd_inductive := by
  intro _ n hn W hW
  obtain ⟨j, rfl⟩ := hn
  obtain ⟨⟨⟨⟨α, ha₁⟩, ⟨β, ha₂⟩, ⟨γ, ha₃⟩, ⟨δ, h_a4_zero⟩, ⟨ε, a6_ne_zero_2⟩⟩, h_combined⟩, h_subsolution⟩ := hW
  simp only [nondivisibility_condition_n, show Odd (2 * j + 1) from ⟨j, rfl⟩, ↓reduceIte] at h_subsolution
  rw [show (2 * j + 1 + 4) / 2 = j + 2 by omega] at ha₃
  rw [show (2 * j + 1 + 5) / 2 = j + 2 + 1 by omega] at h_a4_zero
  rw [show 2 * j + 1 + 3 = 2 * (j + 2) by omega] at a6_ne_zero_2
  rw [show 2 * j + 1 + 4 = 2 * (j + 2) + 1 by omega] at h_subsolution
  simp only [Nat.cast_ofNat] at ha₁ ha₂ ha₃ h_a4_zero a6_ne_zero_2 h_combined h_subsolution ⊢
  have hβ : ¬ 2 ∣ β := fun ⟨b, hb⟩ ↦ h_combined ⟨b, by rw [ha₂, hb]; ring⟩
  have hc : ¬ 2 ∣ γ * γ + 2 * (2 * ε) := by
    rintro ⟨c, hc⟩
    refine h_subsolution ⟨c, ?_⟩
    rw [WeierstrassCurve.b₆, ha₃, a6_ne_zero_2]
    linear_combination (2 : ℤ_[2]) ^ (2 * (j + 2)) * hc
  have hγ : ¬ 2 ∣ γ := fun h ↦ hc (dvd_add (h.mul_left γ) (dvd_mul_right 2 _))
  have hw := two_adic_unit_plus_even (two_adic_unit_product (two_adic_unit_product hβ hγ) hγ)
    (α ^ 2 * ε + 2 * β * ε - α * γ * δ - δ ^ 2)
  have hst : ¬ 2 ∣ α * α + 2 * β ∨ ∃ s' t', α * α + 2 * β = 2 * s' ∧
      2 * δ + α * γ = 2 * t' ∧ ¬ 2 ∣ s' := by
    by_cases hα : 2 ∣ α
    · obtain ⟨a, rfl⟩ := hα
      exact .inr ⟨β + 2 * a ^ 2, δ + a * γ, by ring, by ring, two_adic_unit_plus_even hβ _⟩
    · exact .inl (two_adic_unit_plus_even (two_adic_unit_product hα hα) β)
  obtain ⟨e, u, he, hu, hG⟩ := two_adic_diophantine_factorization _ _ _ _ j hc hw hst
  refine two_adic_valuation_lt_not_div (e := 2 * (j + 2) + e) ?_ hu (by omega)
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, ha₁, ha₂, ha₃, h_a4_zero, a6_ne_zero_2]
  linear_combination (2 : ℤ_[2]) ^ (2 * (j + 2)) * hG

end valuation_height_bounds_4
