module
public import Proofs.diophantine_approximation_3
public import Proofs.log_absval_padic_sum

@[expose] public section

namespace bounded_height_framework_2.height_bound_implications.filtered_submodule_main_theorem

namespace padic_valuation_log_sum

theorem primes_with_nonzero_padic_val_finite_padic_valuation_log_sum {r : ℚ} (hr : r ≠ 0) :
    {q : Nat.Primes | padicValRat q r ≠ 0}.Finite := by
  have kernel_nonzero : r.num.natAbs * r.den ≠ 0 := mul_ne_zero (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)) r.den_nz
  have hfin : {n : ℕ | n ∣ r.num.natAbs * r.den}.Finite :=
    (Nat.divisors (r.num.natAbs * r.den)).finite_toSet.subset fun n hn => Nat.mem_divisors.2 ⟨hn, kernel_nonzero⟩
  refine (hfin.preimage Subtype.val_injective.injOn).subset fun q hq => ?_
  by_contra h
  apply hq
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at h
  have h1 : ¬ ((q : ℕ) : ℤ) ∣ r.num := fun hd => h (dvd_mul_of_dvd_left (Int.natCast_dvd.1 hd) _)
  have h2 : ¬ (q : ℕ) ∣ r.den := fun hd => h (dvd_mul_of_dvd_right hd _)
  rw [padicValRat, padicValInt.eq_zero_of_not_dvd h1, padicValNat.eq_zero_of_not_dvd h2]
  simp

theorem log_abs_r_equals_sum_padic_val_log {r : ℚ} (hr : r ≠ 0) :
    HasSum (fun q : Nat.Primes => (padicValRat q r : ℝ) * Real.log (q : ℕ)) (Real.log |(r : ℝ)|) := by
  have h := (entropy_decomposition_determinant.log_absval_as_sum_padic_valuations r.num).sub (entropy_decomposition_determinant.log_absval_as_sum_padic_valuations (r.den : ℤ))
  have hnum : (r.num : ℝ) ≠ 0 := Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have hden : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
  have nonvanishing_log_representation : Real.log |(r : ℝ)| = Real.log |(r.num : ℝ)| - Real.log |((r.den : ℤ) : ℝ)| := by
    rw [Rat.cast_def, abs_div, Real.log_div (abs_ne_zero.2 hnum) (abs_ne_zero.2 hden)]
    push_cast
    rfl
  rw [nonvanishing_log_representation]
  refine h.congr_fun fun q => ?_
  rw [padicValRat, padicValInt.of_nat, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  ring

end padic_valuation_log_sum

open padic_valuation_log_sum in
theorem padic_val_log_identity_main : padic_val_log_identity := by
  intro φ _ cls x y hx hy
  have hg : (Function.support fun q : Nat.Primes => (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)).Finite := by
    refine (Set.finite_iUnion fun f => primes_with_nonzero_padic_val_finite_padic_valuation_log_sum (hx f)).subset fun q hq => ?_
    refine Set.mem_iUnion.2 ⟨cls q, show padicValRat q (x (cls q)) ≠ 0 from fun h => hq ?_⟩
    simp [h]
  have hh : (Function.support fun q : Nat.Primes => (padicValRat q y : ℝ) * Real.log (q : ℕ)).Finite :=
    (primes_with_nonzero_padic_val_finite_padic_valuation_log_sum hy).subset fun q hq h => hq (by simp [h])
  have hsplit : ∀ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
      (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ) + (padicValRat q y : ℝ) * Real.log (q : ℕ) := by
    intro q
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    rw [padicValRat.mul (hx _) hy]
    push_cast
    ring
  have hy' := (log_abs_r_equals_sum_padic_val_log hy).tsum_eq
  rw [tsum_eq_finsum hh] at hy'
  rw [finsum_congr hsplit, finsum_add_distrib hg hh, hy']

end bounded_height_framework_2.height_bound_implications.filtered_submodule_main_theorem
