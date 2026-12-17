module
public import Proofs.weierstrass_division_poly

@[expose] public section

namespace valuation_height_bounds_4

open scoped Polynomial

variable {L : Type} [Field L]

private lemma polynomial_nonzero_in_ratfunc {Q : L[X]} (hQ : Q ≠ 0) : algebraMap L[X] (RatFunc L) Q ≠ 0 := by
  intro h
  apply hQ
  apply RatFunc.algebraMap_injective L
  rw [h, map_zero]

private lemma ratfunc_num_denom_identity (r : RatFunc L) :
    r * algebraMap L[X] (RatFunc L) r.denom = algebraMap L[X] (RatFunc L) r.num := by
  have h := RatFunc.num_div_denom r
  rw [div_eq_iff (polynomial_nonzero_in_ratfunc r.denom_ne_zero)] at h
  exact h.symm

theorem ratfunc_derivative_quotient_rule_valuation_height_bounds_5 (P Q : L[X]) (hQ : Q ≠ 0) :
    rat_func_derivative (algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q) =
      (algebraMap L[X] (RatFunc L) (Polynomial.derivative P) * algebraMap L[X] (RatFunc L) Q -
          algebraMap L[X] (RatFunc L) P *
            algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) /
        algebraMap L[X] (RatFunc L) Q ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r : RatFunc L,
      r = algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q := ⟨_, rfl⟩
  rw [← hr]
  have hQ' := polynomial_nonzero_in_ratfunc hQ
  have hd' := polynomial_nonzero_in_ratfunc r.denom_ne_zero
  have hm := ratfunc_num_denom_identity r
  have hq : r * algebraMap L[X] (RatFunc L) Q = algebraMap L[X] (RatFunc L) P := by
    rw [hr, div_mul_cancel₀ _ hQ']
  have key : P * r.denom = r.num * Q := by
    apply RatFunc.algebraMap_injective L
    simp only [map_mul]
    linear_combination (-algebraMap L[X] (RatFunc L) r.denom) * hq +
      algebraMap L[X] (RatFunc L) Q * hm
  have F_a_relation : Polynomial.derivative P * r.denom + P * Polynomial.derivative r.denom =
      Polynomial.derivative r.num * Q + r.num * Polynomial.derivative Q := by
    have := congrArg Polynomial.derivative key
    simpa only [Polynomial.derivative_mul] using this
  have e1 := congrArg (algebraMap L[X] (RatFunc L)) key
  have e2 := congrArg (algebraMap L[X] (RatFunc L)) F_a_relation
  simp only [map_mul, map_add] at e1 e2
  unfold rat_func_derivative
  rw [div_eq_div_iff (pow_ne_zero 2 hd') (pow_ne_zero 2 hQ')]
  linear_combination (-(algebraMap L[X] (RatFunc L) r.denom * algebraMap L[X] (RatFunc L) Q)) * e2 +
    (algebraMap L[X] (RatFunc L) (Polynomial.derivative r.denom) * algebraMap L[X] (RatFunc L) Q +
      algebraMap L[X] (RatFunc L) r.denom *
        algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) * e1

theorem rat_func_derivative_quotient_rule_valuation_height_bounds_5 {r : RatFunc L} {P Q : L[X]} (hQ : Q ≠ 0)
    (h : r = algebraMap L[X] (RatFunc L) P / algebraMap L[X] (RatFunc L) Q) :
    rat_func_derivative r =
      (algebraMap L[X] (RatFunc L) (Polynomial.derivative P) * algebraMap L[X] (RatFunc L) Q -
          algebraMap L[X] (RatFunc L) P *
            algebraMap L[X] (RatFunc L) (Polynomial.derivative Q)) /
        algebraMap L[X] (RatFunc L) Q ^ 2 := by
  rw [h]
  exact ratfunc_derivative_quotient_rule_valuation_height_bounds_5 P Q hQ

theorem rat_func_derivative_of_polynomial (P : L[X]) :
    rat_func_derivative (algebraMap L[X] (RatFunc L) P) =
      algebraMap L[X] (RatFunc L) (Polynomial.derivative P) := by
  rw [rat_func_derivative_quotient_rule_valuation_height_bounds_5 (P := P) (Q := 1) one_ne_zero (by rw [map_one, div_one])]
  simp

theorem rat_func_derivative_of_constant (c : L) : rat_func_derivative (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_C, rat_func_derivative_of_polynomial]
  simp

theorem rat_func_derivative_of_X : rat_func_derivative (RatFunc.X : RatFunc L) = 1 := by
  rw [← RatFunc.algebraMap_X, rat_func_derivative_of_polynomial]
  simp

theorem rat_func_derivative_of_zero : rat_func_derivative (0 : RatFunc L) = 0 := by
  have h := rat_func_derivative_of_polynomial (0 : L[X])
  simpa using h

theorem rat_func_derivative_of_algebra_map (c : L) :
    rat_func_derivative (algebraMap L (RatFunc L) c) = 0 := by
  rw [IsScalarTower.algebraMap_apply L L[X] (RatFunc L) c, rat_func_derivative_of_polynomial]
  simp

private lemma rat_func_eq_num_div_denom (r : RatFunc L) :
    r = algebraMap L[X] (RatFunc L) r.num / algebraMap L[X] (RatFunc L) r.denom :=
  (RatFunc.num_div_denom r).symm

theorem rat_func_derivative_add (r s : RatFunc L) :
    rat_func_derivative (r + s) = rat_func_derivative r + rat_func_derivative s := by
  have h1 := r.denom_ne_zero
  have h2 := s.denom_ne_zero
  have a1 := polynomial_nonzero_in_ratfunc h1
  have a2 := polynomial_nonzero_in_ratfunc h2
  have hr := ratfunc_num_denom_identity r
  have hs := ratfunc_num_denom_identity s
  rw [rat_func_derivative_quotient_rule_valuation_height_bounds_5 h1 (rat_func_eq_num_div_denom r), rat_func_derivative_quotient_rule_valuation_height_bounds_5 h2 (rat_func_eq_num_div_denom s),
    rat_func_derivative_quotient_rule_valuation_height_bounds_5 (P := r.num * s.denom + s.num * r.denom) (mul_ne_zero h1 h2) (by
      rw [eq_div_iff (polynomial_nonzero_in_ratfunc (mul_ne_zero h1 h2))]
      simp only [map_mul, map_add]
      linear_combination algebraMap L[X] (RatFunc L) s.denom * hr +
        algebraMap L[X] (RatFunc L) r.denom * hs)]
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  field_simp
  ring

theorem rat_func_derivative_mul (r s : RatFunc L) :
    rat_func_derivative (r * s) = rat_func_derivative r * s + r * rat_func_derivative s := by
  have h1 := r.denom_ne_zero
  have h2 := s.denom_ne_zero
  have a1 := polynomial_nonzero_in_ratfunc h1
  have a2 := polynomial_nonzero_in_ratfunc h2
  have hr := ratfunc_num_denom_identity r
  have hs := ratfunc_num_denom_identity s
  have scaled_lambda := rat_func_eq_num_div_denom r
  have e_image_finset := rat_func_eq_num_div_denom s
  rw [rat_func_derivative_quotient_rule_valuation_height_bounds_5 h1 scaled_lambda, rat_func_derivative_quotient_rule_valuation_height_bounds_5 h2 e_image_finset,
    rat_func_derivative_quotient_rule_valuation_height_bounds_5 (P := r.num * s.num) (mul_ne_zero h1 h2) (by
      rw [eq_div_iff (polynomial_nonzero_in_ratfunc (mul_ne_zero h1 h2))]
      simp only [map_mul]
      linear_combination (s * algebraMap L[X] (RatFunc L) s.denom) * hr +
        algebraMap L[X] (RatFunc L) r.num * hs)]
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  clear scaled_lambda e_image_finset
  set a := algebraMap L[X] (RatFunc L) r.num
  set b := algebraMap L[X] (RatFunc L) r.denom
  set c := algebraMap L[X] (RatFunc L) s.num
  set d := algebraMap L[X] (RatFunc L) s.denom
  set a' := algebraMap L[X] (RatFunc L) (Polynomial.derivative r.num)
  set b' := algebraMap L[X] (RatFunc L) (Polynomial.derivative r.denom)
  set c' := algebraMap L[X] (RatFunc L) (Polynomial.derivative s.num)
  set d' := algebraMap L[X] (RatFunc L) (Polynomial.derivative s.denom)
  clear_value a b c d a' b' c' d'
  rw [show r = a / b by rw [eq_div_iff a1]; exact hr,
    show s = c / d by rw [eq_div_iff a2]; exact hs]
  field_simp
  ring

theorem rat_func_derivative_smul (c : L) (r : RatFunc L) :
    rat_func_derivative (RatFunc.C c * r) = RatFunc.C c * rat_func_derivative r := by
  rw [rat_func_derivative_mul, rat_func_derivative_of_constant, zero_mul, zero_add]

theorem rat_func_derivative_neg (r : RatFunc L) : rat_func_derivative (-r) = -rat_func_derivative r := by
  have h := rat_func_derivative_add r (-r)
  rw [add_neg_cancel, rat_func_derivative_of_zero] at h
  linear_combination -h

theorem rat_func_derivative_sub (r s : RatFunc L) :
    rat_func_derivative (r - s) = rat_func_derivative r - rat_func_derivative s := by
  rw [sub_eq_add_neg, rat_func_derivative_add, rat_func_derivative_neg, ← sub_eq_add_neg]

theorem rat_func_derivative_finset_sum {ι : Type} (s : Finset ι) (f : ι → RatFunc L) :
    rat_func_derivative (∑ i ∈ s, f i) = ∑ i ∈ s, rat_func_derivative (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, rat_func_derivative_of_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rat_func_derivative_add, ih]

theorem rat_func_derivative_pow (r : RatFunc L) (n : ℕ) :
    rat_func_derivative (r ^ n) = n * r ^ (n - 1) * rat_func_derivative r := by
  induction n with
  | zero =>
    rw [pow_zero, ← map_one (algebraMap L[X] (RatFunc L)), rat_func_derivative_of_polynomial]
    simp
  | succ n ih =>
    rw [pow_succ, rat_func_derivative_mul, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
      ring

theorem rat_func_derivative_aeval (I : RatFunc L) (P : L[X]) :
    rat_func_derivative (Polynomial.aeval I P) =
      Polynomial.aeval I (Polynomial.derivative P) * rat_func_derivative I := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, rat_func_derivative_add, hP, hQ, Polynomial.derivative_add, map_add,
      add_mul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      rat_func_derivative_mul, rat_func_derivative_pow, rat_func_derivative_of_algebra_map]
    simp only [map_mul, map_natCast]
    ring

theorem rat_func_derivative_div (r s : RatFunc L) (hs : s ≠ 0) :
    rat_func_derivative (r / s) = (rat_func_derivative r * s - r * rat_func_derivative s) / s ^ 2 := by
  have h := rat_func_derivative_mul (r / s) s
  have hc : r / s * s = r := div_mul_cancel₀ r hs
  rw [hc] at h
  rw [eq_div_iff (pow_ne_zero 2 hs)]
  linear_combination (-s) * h - rat_func_derivative s * hc

end valuation_height_bounds_4
