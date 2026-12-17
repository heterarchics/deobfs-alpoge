module
public import Proofs.weierstrass_torsion_valuation

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace elliptic_torsion_valuation


lemma sum_of_two_squares_mod_p_divisibility (p : ℕ) (hp : p.Prime) (l : ℤ) (hl : (p : ℤ) ∣ l ^ 2 + 1) :
    ∃ a b : ℤ, a ^ 2 + b ^ 2 = p ∧ (p : ℤ) ∣ a + b * l := by
  have := Fact.mk hp
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(l : ZMod p), ?_⟩
    have h0 : ((l ^ 2 + 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hl
    push_cast at h0
    linear_combination -h0
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (ZMod.exists_sq_eq_neg_one_iff.1 hsq)
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have h_eq_zero : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p := by exact_mod_cast hab
  have log_height_division_bound : (p : ℤ) ∣ (a + b * l) * (a - b * l) := by
    have : ((a : ℤ) + b * l) * (a - b * l) = p - b ^ 2 * (l ^ 2 + 1) := by
      linear_combination h_eq_zero
    rw [this]
    exact dvd_sub dvd_rfl (dvd_mul_of_dvd_right hl _)
  rcases hpz.dvd_or_dvd log_height_division_bound with h | h
  · exact ⟨a, b, h_eq_zero, h⟩
  · refine ⟨a, -b, by linear_combination h_eq_zero, ?_⟩
    simpa [sub_eq_add_neg] using h

private lemma bounded_representatives_mod_prime (p : ℕ) (hp : p.Prime) (l : ℤ) :
    ∃ (a b : ℤ) (s : ℕ), (a ≠ 0 ∨ b ≠ 0) ∧ (s * s : ℤ) < p ∧ a ≤ s ∧ -(s : ℤ) ≤ a ∧ b ≤ s ∧
      -(s : ℤ) ≤ b ∧ (p : ℤ) ∣ a - l * b := by
  have := Fact.mk hp
  have homogeneous_submodule_as_span : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
  have hps : p < (Nat.sqrt p + 1) * (Nat.sqrt p + 1) := Nat.lt_succ_sqrt p
  have hsne : Nat.sqrt p * Nat.sqrt p ≠ p := by
    intro h
    have hd : Nat.sqrt p ∣ p := ⟨Nat.sqrt p, h.symm⟩
    rcases (Nat.dvd_prime hp).1 hd with h1 | h1
    · rw [h1] at h; exact hp.one_lt.ne (by simpa using h)
    · rw [h1] at h; nlinarith [hp.one_lt]
  have hslt : Nat.sqrt p * Nat.sqrt p < p := lt_of_le_of_ne homogeneous_submodule_as_span hsne
  have hcard : (Finset.univ : Finset (ZMod p)).card <
      ((Finset.range (Nat.sqrt p + 1)) ×ˢ (Finset.range (Nat.sqrt p + 1))).card := by
    rw [Finset.card_univ, ZMod.card, Finset.card_product, Finset.card_range]
    exact hps
  obtain ⟨q₁, hq₁, q₂, hq₂, kernel_nonzero, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun q : ℕ × ℕ => (q.1 : ZMod p) - (l : ZMod p) * (q.2 : ZMod p))
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq₁ hq₂
  refine ⟨(q₁.1 : ℤ) - q₂.1, (q₁.2 : ℤ) - q₂.2, Nat.sqrt p, ?_, by exact_mod_cast hslt,
    by omega, by omega, by omega, by omega, ?_⟩
  · by_contra h
    rw [not_or, not_not, not_not] at h
    exact kernel_nonzero (Prod.ext (by omega) (by omega))
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination hf

lemma eisenstein_norm_representing_prime (p : ℕ) (hp : p.Prime) (p_ge_five : 5 ≤ p) (l : ℤ)
    (hl : (p : ℤ) ∣ l ^ 2 + l + 1) :
    ∃ a b : ℤ, a ^ 2 - a * b + b ^ 2 = p ∧ (p : ℤ) ∣ a + b * l := by
  obtain ⟨a, b, s, h_mul_eq_one_2, log_height_upper_bound_height_bounds_and_monotonicity, imaginary_part_inequality, main_implication_one_holds_number_theoretic_transfer, hb1, hb2, hcong⟩ := bounded_representatives_mod_prime p hp l
  have hN : (p : ℤ) ∣ a ^ 2 + a * b + b ^ 2 := by
    have : a ^ 2 + a * b + b ^ 2 = (a - l * b) * (a + l * b + b) + b ^ 2 * (l ^ 2 + l + 1) := by
      ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left hcong _) (dvd_mul_of_dvd_right hl _)
  have hpos : 0 < a ^ 2 + a * b + b ^ 2 := by
    rcases h_mul_eq_one_2 with h | h
    · have : 0 < a ^ 2 := by positivity
      nlinarith [sq_nonneg (a + 2 * b), sq_nonneg b]
    · have : 0 < b ^ 2 := by positivity
      nlinarith [sq_nonneg (2 * a + b), sq_nonneg a]
  have e1 : a ^ 2 ≤ s * s := by
    nlinarith [mul_nonneg (sub_nonneg.2 imaginary_part_inequality) (neg_le_iff_add_nonneg.1 main_implication_one_holds_number_theoretic_transfer)]
  have e2 : b ^ 2 ≤ s * s := by
    nlinarith [mul_nonneg (sub_nonneg.2 hb1) (neg_le_iff_add_nonneg.1 hb2)]
  have eval_rename_sum_inr_eq_aeval_map : a * b ≤ s * s := by
    nlinarith [mul_nonneg (sub_nonneg.2 imaginary_part_inequality) (neg_le_iff_add_nonneg.1 hb2),
      mul_nonneg (neg_le_iff_add_nonneg.1 main_implication_one_holds_number_theoretic_transfer) (sub_nonneg.2 hb1)]
  have hlt : a ^ 2 + a * b + b ^ 2 < 3 * p := by linarith
  obtain ⟨k, hk⟩ := hN
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
  have transition_matrix_existence : 0 < k := by
    by_contra h
    push Not at h
    nlinarith
  have k_at_least_three : k < 3 := by
    by_contra h
    push Not at h
    nlinarith
  have hk' : a ^ 2 + a * b + b ^ 2 = p := by
    interval_cases k
    · linarith
    · exfalso
      rcases Int.even_or_odd a with ⟨c, hc⟩ | ⟨c, hc⟩ <;>
        rcases Int.even_or_odd b with ⟨d, hd⟩ | ⟨d, hd⟩ <;> subst hc hd
      · have h4 : (p : ℤ) = 2 * (c ^ 2 + c * d + d ^ 2) := by linarith
        have h2p : (2 : ℤ) ∣ p := ⟨_, h4⟩
        have h_two_dvd_p : (2 : ℕ) ∣ p := by exact_mod_cast h2p
        rcases (Nat.dvd_prime hp).1 h_two_dvd_p with h | h <;> omega
      all_goals (ring_nf at hk; omega)
  refine ⟨a, -b, by linear_combination hk', ?_⟩
  have : a + -b * l = a - l * b := by ring
  rw [this]; exact hcong


end elliptic_torsion_valuation

end valuation_height_bounds_4
