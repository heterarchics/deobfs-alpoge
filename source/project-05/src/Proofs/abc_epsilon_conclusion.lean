module

public import Proofs.radical_abc_bound

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

private lemma subadditive_triple_product (hmul : ∀ m n : ℕ, radical_diophantine_approximation_height_bounds (m * n) ≤ radical_diophantine_approximation_height_bounds m * radical_diophantine_approximation_height_bounds n) (x y w : ℤ) :
    def_abs_int_to_nat (x * y * w) ≤ def_abs_int_to_nat x * def_abs_int_to_nat y * def_abs_int_to_nat w := by
  simp only [def_abs_int_to_nat, Int.natAbs_mul]
  exact (hmul _ _).trans (Nat.mul_le_mul_right _ (hmul _ _))

private lemma gcd_sum_zero_bound (delta_bound_hypothesis : radical_submultiplicative_properties) (hprim : radical_bound_by_prime_power_valuation_height_bounds_5_2) {z r c : ℤ}
    {d n : ℕ} (hd : 1 ≤ d) (hz : z ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0)
    (h : z ^ d + r = c * (n.factorial : ℤ)) :
    Int.gcd (z ^ d) r * def_abs_int_to_nat (z ^ d / (Int.gcd (z ^ d) r : ℤ) * (r / (Int.gcd (z ^ d) r : ℤ)) *
      (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ))) ≤
        z.natAbs * r.natAbs * (c.natAbs * 4 ^ n) := by
  obtain ⟨hmul, house_pow_le_pow_house, hle, hmono⟩ := delta_bound_hypothesis
  have hga : (Int.gcd (z ^ d) r : ℤ) ∣ z ^ d := Int.gcd_dvd_left ..
  have hgb : (Int.gcd (z ^ d) r : ℤ) ∣ r := Int.gcd_dvd_right ..
  have alg_elem_in_bot_over_alg_closed : (Int.gcd (z ^ d) r : ℤ) ∣ -(c * (n.factorial : ℤ)) := by
    rw [dvd_neg, ← h]
    exact dvd_add hga hgb
  have derivation_valuation_transfer_from_hypotheses : -(c * (n.factorial : ℤ)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hc (by exact_mod_cast n.factorial_ne_zero))
  have h₁ : def_abs_int_to_nat (z ^ d / (Int.gcd (z ^ d) r : ℤ)) ≤ z.natAbs :=
    calc def_abs_int_to_nat (z ^ d / (Int.gcd (z ^ d) r : ℤ)) ≤ def_abs_int_to_nat (z ^ d) :=
          hmono _ _ (Int.natAbs_dvd_natAbs.mpr (Int.ediv_dvd_of_dvd hga)) (by simp [hz])
      _ = radical_diophantine_approximation_height_bounds z.natAbs := by rw [def_abs_int_to_nat, Int.natAbs_pow, house_pow_le_pow_house _ _ hd]
      _ ≤ z.natAbs := hle _ (Int.natAbs_pos.mpr hz)
  have h₂ : Int.gcd (z ^ d) r * def_abs_int_to_nat (r / (Int.gcd (z ^ d) r : ℤ)) ≤ r.natAbs := by
    have hq : r / (Int.gcd (z ^ d) r : ℤ) ≠ 0 := by
      intro h0
      exact hr (by rw [← Int.mul_ediv_cancel' hgb, h0, mul_zero])
    calc Int.gcd (z ^ d) r * def_abs_int_to_nat (r / (Int.gcd (z ^ d) r : ℤ))
        ≤ Int.gcd (z ^ d) r * (r / (Int.gcd (z ^ d) r : ℤ)).natAbs :=
          Nat.mul_le_mul_left _ (hle _ (Int.natAbs_pos.mpr hq))
      _ = r.natAbs := by
          conv_rhs => rw [← Int.mul_ediv_cancel' hgb]
          rw [Int.natAbs_mul, Int.natAbs_natCast]
  have h₃ : def_abs_int_to_nat (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ)) ≤ c.natAbs * 4 ^ n :=
    calc def_abs_int_to_nat (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ))
        ≤ def_abs_int_to_nat (-(c * (n.factorial : ℤ))) :=
          hmono _ _ (Int.natAbs_dvd_natAbs.mpr (Int.ediv_dvd_of_dvd alg_elem_in_bot_over_alg_closed)) (by simpa using derivation_valuation_transfer_from_hypotheses)
      _ ≤ radical_diophantine_approximation_height_bounds c.natAbs * radical_diophantine_approximation_height_bounds n.factorial := by
          simpa [def_abs_int_to_nat, Int.natAbs_mul] using hmul c.natAbs n.factorial
      _ ≤ c.natAbs * 4 ^ n :=
          Nat.mul_le_mul (hle _ (Int.natAbs_pos.mpr hc))
            (hprim _ _ n.factorial_ne_zero fun p hp hpd => (hp.dvd_factorial).mp hpd)
  calc Int.gcd (z ^ d) r * def_abs_int_to_nat (z ^ d / (Int.gcd (z ^ d) r : ℤ) *
        (r / (Int.gcd (z ^ d) r : ℤ)) * (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ)))
      ≤ Int.gcd (z ^ d) r * (def_abs_int_to_nat (z ^ d / (Int.gcd (z ^ d) r : ℤ)) *
          def_abs_int_to_nat (r / (Int.gcd (z ^ d) r : ℤ)) *
          def_abs_int_to_nat (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ))) :=
        Nat.mul_le_mul_left _ (subadditive_triple_product hmul _ _ _)
    _ = def_abs_int_to_nat (z ^ d / (Int.gcd (z ^ d) r : ℤ)) *
          (Int.gcd (z ^ d) r * def_abs_int_to_nat (r / (Int.gcd (z ^ d) r : ℤ))) *
          def_abs_int_to_nat (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ)) := by ring
    _ ≤ z.natAbs * r.natAbs * (c.natAbs * 4 ^ n) := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃

private lemma power_bound_monotone_valuation_height_bounds_5 {ε K M g R X : ℝ} (hε : 0 < ε) (hM : 0 < M) (hg : 1 ≤ g)
    (hR : 0 ≤ R) (hX : g * R ≤ X) (h : M ≤ K * g * R ^ (1 + ε)) : M ≤ K * X ^ (1 + ε) := by
  have hb : g * R ^ (1 + ε) ≤ X ^ (1 + ε) :=
    calc g * R ^ (1 + ε) ≤ g ^ (1 + ε) * R ^ (1 + ε) :=
          mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hg (by linarith)) (by positivity)
      _ = (g * R) ^ (1 + ε) := (Real.mul_rpow (by positivity) hR).symm
      _ ≤ X ^ (1 + ε) := Real.rpow_le_rpow (by positivity) hX (by linarith)
  have hK : 0 ≤ K := by
    by_contra hK
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hK).le (by positivity : 0 ≤ g * R ^ (1 + ε))
    rw [← mul_assoc] at this
    linarith
  calc M ≤ K * (g * R ^ (1 + ε)) := by rwa [← mul_assoc]
    _ ≤ K * X ^ (1 + ε) := mul_le_mul_of_nonneg_left hb hK

theorem positive_epsilon_implies_abc_conclusion : prop_positive_epsilon_implies_conclusion_c := by
  intro delta_bound_hypothesis hprim ε K hε hK z r c d n hd hz hr hc h
  have key := hK (z ^ d) r (-(c * (n.factorial : ℤ))) (by rw [← h]; ring) (pow_ne_zero _ hz) hr
    (neg_ne_zero.mpr (mul_ne_zero hc (by exact_mod_cast n.factorial_ne_zero)))
  have h_extra_55 : |(z : ℝ)| ^ d ≤ ((max |z ^ d| (max |r| |-(c * (n.factorial : ℤ))|) : ℤ) : ℝ) := by
    rw [← abs_pow]
    exact_mod_cast le_max_left _ _
  have logHeight_nat_bound := (Nat.cast_le (α := ℝ)).mpr (gcd_sum_zero_bound delta_bound_hypothesis hprim hd hz hr hc h)
  push_cast [Nat.cast_natAbs, Int.cast_abs] at logHeight_nat_bound
  refine power_bound_monotone_valuation_height_bounds_5 hε (pow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hz)) _) ?_
    (Nat.cast_nonneg _) (logHeight_nat_bound.trans_eq (by ring)) (h_extra_55.trans key)
  exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hr

end valuation_height_bounds_4
