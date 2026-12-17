import Proofs.derivation_height_bundle

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle.row_height_bound_property

open diophantine_approximation_height_bounds bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.height_bound_framework_2

theorem ht_eq_log_max_num_den_diophantine_approximation_main_6 (q : ℚ) : ht q = Real.log (max q.num.natAbs q.den : ℕ) := by
  unfold ht; rw [Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]

theorem denominator_bound_inequality (w : Option Nat.Primes) (q : ℚ) :
    weighted_norm_adelic_transcendence_setup w (q.den : ℚ) * max 1 (weighted_norm_adelic_transcendence_setup w q) ≤ bound (ht q) w := by
  rcases w with _ | p
  · have hd : (0 : ℝ) < q.den := by exact_mod_cast q.pos
    have hq : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    have hn : ((q.num.natAbs : ℕ) : ℝ) = |(q.num : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hm : (0 : ℝ) < ((max q.num.natAbs q.den : ℕ) : ℝ) :=
      Nat.cast_pos.2 (lt_of_lt_of_le q.pos (le_max_right _ _))
    have hl : |((q.den : ℚ) : ℝ)| * max 1 |(q : ℝ)| = max |(q.num : ℝ)| q.den := by
      rw [Rat.cast_natCast, abs_of_pos hd, mul_max_of_nonneg _ _ hd.le, mul_one, max_comm, ← hq, abs_mul,
        abs_of_pos hd, mul_comm]
    change |((q.den : ℚ) : ℝ)| * max 1 |(q : ℝ)| ≤ Real.exp (ht q)
    rw [ht_eq_log_max_num_den_diophantine_approximation_main_6, Real.exp_log hm, hl, Nat.cast_max, hn]
  · haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    have h1 : padicNorm p (q.den : ℚ) ≤ 1 := padicNorm.of_nat _
    have h2 : padicNorm p (q.den : ℚ) * padicNorm p q ≤ 1 := by
      rw [← padicNorm.mul, mul_comm, Rat.mul_den_eq_num]
      exact padicNorm.of_int _
    change ((padicNorm p (q.den : ℚ) : ℚ) : ℝ) * max 1 ((padicNorm p q : ℚ) : ℝ) ≤ 1
    have h0 : (0 : ℝ) ≤ ((padicNorm p (q.den : ℚ) : ℚ) : ℝ) := by exact_mod_cast padicNorm.nonneg _
    rw [mul_max_of_nonneg _ _ h0, mul_one]
    exact max_le (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem low_rank_decomp_key_ineq (Λ : ℝ) (w : Option Nat.Primes) : 0 ≤ bound Λ w := by
  rcases w with _ | p
  · exact (Real.exp_pos Λ).le
  · exact zero_le_one

theorem bound_product_equals_bound_sum {α : Type} (S : Finset α) (h : α → ℝ) (w : Option Nat.Primes) :
    ∏ a ∈ S, bound (h a) w = bound (∑ a ∈ S, h a) w := by
  rcases w with _ | p
  · exact (Real.exp_sum S h).symm
  · exact Finset.prod_const_one

end bounded_height_framework.height_conjecture_bundle.row_height_bound_property
