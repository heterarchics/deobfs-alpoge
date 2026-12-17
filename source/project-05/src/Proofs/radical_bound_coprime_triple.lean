module
public import Proofs.radical_abc_bound

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

variable {ε K : ℝ}

private theorem max_abs_bound_positive_coprime_triple (h : abc_inequality ε K) {u v w : ℤ} (hs : u + v + w = 0)
    (hu : 0 < u) (boolean_component_weight : 0 < v) (huv : IsCoprime u v) :
    ((max |u| (max |v| |w|) : ℤ) : ℝ) ≤ K * (def_abs_int_to_nat (u * v * w) : ℝ) ^ (1 + ε) := by
  lift u to ℕ using hu.le
  lift v to ℕ using boolean_component_weight.le
  obtain rfl : w = -((u + v : ℕ) : ℤ) := by push_cast; linarith
  have hcop : u.Coprime v := by
    rwa [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast] at huv
  have hmax : max |(u : ℤ)| (max |(v : ℤ)| |-((u + v : ℕ) : ℤ)|) = ((u + v : ℕ) : ℤ) := by
    simp only [abs_neg, Nat.abs_cast]
    omega
  have delta_bound_hypothesis : def_abs_int_to_nat ((u : ℤ) * v * -((u + v : ℕ) : ℤ)) = radical_diophantine_approximation_height_bounds (u * v * (u + v)) := by
    rw [def_abs_int_to_nat, show (u : ℤ) * v * -((u + v : ℕ) : ℤ) = -((u * v * (u + v) : ℕ) : ℤ) by
      push_cast; ring, Int.natAbs_neg, Int.natAbs_natCast]
  rw [hmax, delta_bound_hypothesis]
  exact_mod_cast h u v (u + v) (by exact_mod_cast hu) (by exact_mod_cast boolean_component_weight) hcop rfl

private theorem max_abs_bound_same_sign_coprime_triple (h : abc_inequality ε K) {u v w : ℤ} (hs : u + v + w = 0)
    (bounded_dep_constant : (0 < u ∧ 0 < v) ∨ (u < 0 ∧ v < 0)) (huv : IsCoprime u v) :
    ((max |u| (max |v| |w|) : ℤ) : ℝ) ≤ K * (def_abs_int_to_nat (u * v * w) : ℝ) ^ (1 + ε) := by
  rcases bounded_dep_constant with ⟨hu, boolean_component_weight⟩ | ⟨hu, boolean_component_weight⟩
  · exact max_abs_bound_positive_coprime_triple h hs hu boolean_component_weight huv
  · have := max_abs_bound_positive_coprime_triple h (u := -u) (v := -v) (w := -w) (by linarith) (by linarith)
      (by linarith) huv.neg_neg
    rwa [abs_neg, abs_neg, abs_neg, show -u * -v * -w = -(u * v * w) by ring, def_abs_int_to_nat,
      Int.natAbs_neg, ← def_abs_int_to_nat] at this

private theorem coprime_sum_zero_implies_coprime_third {u v w : ℤ} (hs : u + v + w = 0)
    (huv : IsCoprime u v) : IsCoprime u w := by
  obtain ⟨x, y, hxy⟩ := huv
  exact ⟨x - y, -y, by linear_combination hxy - y * hs⟩

private theorem max_abs_bound_nonzero_coprime_triple (h : abc_inequality ε K) {a b c : ℤ} (hs : a + b + c = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b) :
    ((max |a| (max |b| |c|) : ℤ) : ℝ) ≤ K * (def_abs_int_to_nat (a * b * c) : ℝ) ^ (1 + ε) := by
  have hac : IsCoprime a c := coprime_sum_zero_implies_coprime_third hs hab
  have hbc : IsCoprime b c := coprime_sum_zero_implies_coprime_third (by linarith) hab.symm
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb
  · exact max_abs_bound_same_sign_coprime_triple h hs (.inr ⟨ha, hb⟩) hab
  · rcases hc.lt_or_gt with hc | hc
    · have := max_abs_bound_same_sign_coprime_triple h (u := a) (v := c) (w := b) (by linarith)
        (.inr ⟨ha, hc⟩) hac
      rwa [max_comm |c|, mul_right_comm] at this
    · have := max_abs_bound_same_sign_coprime_triple h (u := b) (v := c) (w := a) (by linarith)
        (.inl ⟨hb, hc⟩) hbc
      rwa [max_comm |c|, max_left_comm, show b * c * a = a * b * c by ring] at this
  · rcases hc.lt_or_gt with hc | hc
    · have := max_abs_bound_same_sign_coprime_triple h (u := b) (v := c) (w := a) (by linarith)
        (.inr ⟨hb, hc⟩) hbc
      rwa [max_comm |c|, max_left_comm, show b * c * a = a * b * c by ring] at this
    · have := max_abs_bound_same_sign_coprime_triple h (u := a) (v := c) (w := b) (by linarith)
        (.inl ⟨ha, hc⟩) hac
      rwa [max_comm |c|, mul_right_comm] at this
  · exact max_abs_bound_same_sign_coprime_triple h hs (.inl ⟨ha, hb⟩) hab

theorem alias_main_radical_bound : implication_to_valuation_height_bounds_5_2 := by
  intro _ ε K _ h a b c hs ha hb hc
  set g := Int.gcd a b with hg
  have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_left b ha
  have alg_elem_in_bot_over_alg_closed : (g : ℤ) ∣ c := by
    rw [show c = -(a + b) by linarith]
    exact (dvd_add (Int.gcd_dvd_left a b) (Int.gcd_dvd_right a b)).neg_right
  have ha' := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
  have hb' := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
  have hc' := Int.mul_ediv_cancel' alg_elem_in_bot_over_alg_closed
  rw [← hg] at ha' hb'
  set a' := a / (g : ℤ)
  set b' := b / (g : ℤ)
  set c' := c / (g : ℤ)
  have gcd_ne_zero : (0 : ℤ) < g := by exact_mod_cast hg0
  have hs' : a' + b' + c' = 0 := by
    have : (g : ℤ) * (a' + b' + c') = 0 := by linear_combination ha' + hb' + hc' + hs
    exact (mul_eq_zero.mp this).resolve_left gcd_ne_zero.ne'
  have hcop : IsCoprime a' b' :=
    Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_ediv_gcd_ediv_gcd hg0)
  have key := max_abs_bound_nonzero_coprime_triple h hs' (right_ne_zero_of_mul (ha'.symm ▸ ha))
    (right_ne_zero_of_mul (hb'.symm ▸ hb)) (right_ne_zero_of_mul (hc'.symm ▸ hc)) hcop
  have hmax : max |a| (max |b| |c|) = g * max |a'| (max |b'| |c'|) := by
    rw [← ha', ← hb', ← hc', abs_mul, abs_mul, abs_mul, abs_of_pos gcd_ne_zero,
      mul_max_of_nonneg _ _ gcd_ne_zero.le, mul_max_of_nonneg _ _ gcd_ne_zero.le]
  rw [hmax, Int.cast_mul, Int.cast_natCast, mul_comm K, mul_assoc]
  exact mul_le_mul_of_nonneg_left key (by positivity)

end valuation_height_bounds_4
