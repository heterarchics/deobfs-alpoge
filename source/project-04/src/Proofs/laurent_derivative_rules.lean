module
public import Proofs.rational_modular_forms

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

private noncomputable def laurent_derivative_valuation_height_bounds_5 (f : LaurentSeries ℂ) : LaurentSeries ℂ where
  coeff n := n * f.coeff n
  isPWO_support' := f.isPWO_support.mono fun n hn => by
    simp only [Function.mem_support, ne_eq, HahnSeries.mem_support] at hn ⊢
    exact right_ne_zero_of_mul hn

private theorem laurent_derivative_coeff_valuation_height_bounds_5 (f : LaurentSeries ℂ) (n : ℤ) : (laurent_derivative_valuation_height_bounds_5 f).coeff n = n * f.coeff n :=
  rfl

private theorem laurent_derivative_support_subset (f : LaurentSeries ℂ) : (laurent_derivative_valuation_height_bounds_5 f).support ⊆ f.support :=
  fun n hn => by
    rw [HahnSeries.mem_support, laurent_derivative_coeff_valuation_height_bounds_5] at hn
    exact (HahnSeries.mem_support _ _).2 (right_ne_zero_of_mul hn)

private theorem laurent_derivative_additive (f g : LaurentSeries ℂ) : laurent_derivative_valuation_height_bounds_5 (f + g) = laurent_derivative_valuation_height_bounds_5 f + laurent_derivative_valuation_height_bounds_5 g := by
  ext n
  simp only [laurent_derivative_coeff_valuation_height_bounds_5, HahnSeries.coeff_add, mul_add]

private theorem laurent_scalar_mul_coeff (c : ℂ) (f : LaurentSeries ℂ) (n : ℤ) :
    (algebraMap ℂ (LaurentSeries ℂ) c * f).coeff n = c * f.coeff n := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private theorem laurent_derivative_scalar_mul (c : ℂ) (f : LaurentSeries ℂ) :
    laurent_derivative_valuation_height_bounds_5 (algebraMap ℂ (LaurentSeries ℂ) c * f) = algebraMap ℂ (LaurentSeries ℂ) c * laurent_derivative_valuation_height_bounds_5 f := by
  ext n
  rw [laurent_derivative_coeff_valuation_height_bounds_5, laurent_scalar_mul_coeff, laurent_scalar_mul_coeff, laurent_derivative_coeff_valuation_height_bounds_5]
  ring

private theorem laurent_derivative_one : laurent_derivative_valuation_height_bounds_5 1 = 0 := by
  ext n
  rw [laurent_derivative_coeff_valuation_height_bounds_5, HahnSeries.coeff_one, HahnSeries.coeff_zero]
  split_ifs with h <;> simp [h]

private theorem laurent_derivative_product_rule_valuation_height_bounds_5 (f g : LaurentSeries ℂ) :
    laurent_derivative_valuation_height_bounds_5 (f * g) = laurent_derivative_valuation_height_bounds_5 f * g + f * laurent_derivative_valuation_height_bounds_5 g := by
  ext n
  rw [HahnSeries.coeff_add, HahnSeries.coeff_mul_left' f.isPWO_support (laurent_derivative_support_subset f),
    HahnSeries.coeff_mul_right' g.isPWO_support (laurent_derivative_support_subset g), laurent_derivative_coeff_valuation_height_bounds_5,
    HahnSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun nat_log_eval hij => ?_
  obtain ⟨-, -, hsum⟩ := Finset.mem_antidiagonal.1 hij
  rw [laurent_derivative_coeff_valuation_height_bounds_5, laurent_derivative_coeff_valuation_height_bounds_5, ← hsum]
  push_cast
  ring

private theorem derivative_coeff_zero_is_zero (f : LaurentSeries ℂ) : (laurent_derivative_valuation_height_bounds_5 f).coeff 0 = 0 := by
  simp [laurent_derivative_coeff_valuation_height_bounds_5]

private theorem derivative_power_rule (J : LaurentSeries ℂ) (n : ℕ) :
    J * laurent_derivative_valuation_height_bounds_5 (J ^ n) = (n : LaurentSeries ℂ) * (J ^ n * laurent_derivative_valuation_height_bounds_5 J) := by
  induction n with
  | zero => simp [laurent_derivative_one]
  | succ n ih =>
    rw [pow_succ, laurent_derivative_product_rule_valuation_height_bounds_5]
    push_cast
    linear_combination J * ih

private theorem scalar_mul_coeff (k : ℕ) (x : LaurentSeries ℂ) (n : ℤ) :
    ((k : LaurentSeries ℂ) * x).coeff n = k * x.coeff n := by
  rw [← nsmul_eq_mul, HahnSeries.coeff_smul, nsmul_eq_mul]

private theorem power_derivative_coeff_zero {J : LaurentSeries ℂ} (left_kernel_of_one_minus_eps : J ≠ 0) (k a : ℕ) :
    (J ^ k * laurent_derivative_valuation_height_bounds_5 (J ^ a)).coeff 0 = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [laurent_derivative_one]
  have key : ((k + a : ℕ) : LaurentSeries ℂ) * (J ^ k * laurent_derivative_valuation_height_bounds_5 (J ^ a)) =
      (a : LaurentSeries ℂ) * laurent_derivative_valuation_height_bounds_5 (J ^ (k + a)) := by
    refine mul_left_cancel₀ left_kernel_of_one_minus_eps ?_
    linear_combination ((k + a : ℕ) : LaurentSeries ℂ) * J ^ k * derivative_power_rule J a -
      (a : LaurentSeries ℂ) * derivative_power_rule J (k + a)
  have := congrArg (fun x : LaurentSeries ℂ => x.coeff 0) key
  simp only [scalar_mul_coeff, derivative_coeff_zero_is_zero, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast (by omega : k + a ≠ 0))

private theorem aeval_derivative_coeff_zero {J : LaurentSeries ℂ} (left_kernel_of_one_minus_eps : J ≠ 0)
    (P : Polynomial ℂ) (k : ℕ) : (J ^ k * laurent_derivative_valuation_height_bounds_5 (Polynomial.aeval J P)).coeff 0 = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, laurent_derivative_additive, mul_add, HahnSeries.coeff_add, hP, hQ, add_zero]
  | monomial a c =>
    rw [Polynomial.aeval_monomial, laurent_derivative_scalar_mul, mul_left_comm, laurent_scalar_mul_coeff,
      power_derivative_coeff_zero left_kernel_of_one_minus_eps, mul_zero]

private theorem support_lower_bound {x : LaurentSeries ℂ} {a n : ℤ} (hx : ∀ m < a, x.coeff m = 0)
    (hn : n ∈ x.support) : a ≤ n := by
  by_contra h
  exact (HahnSeries.mem_support _ _).1 hn (hx n (not_le.1 h))

private theorem product_coeff_below_sum_vanishes {x y : LaurentSeries ℂ} {a b : ℤ} (hx : ∀ m < a, x.coeff m = 0)
    (hy : ∀ m < b, y.coeff m = 0) {n : ℤ} (hn : n < a + b) : (x * y).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun nat_log_eval hij => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hij
  have := support_lower_bound hx h1
  have := support_lower_bound hy h2
  omega

private theorem product_coeff_at_sum_valuation {x y : LaurentSeries ℂ} {a b : ℤ} (hx : ∀ m < a, x.coeff m = 0)
    (hy : ∀ m < b, y.coeff m = 0) : (x * y).coeff (a + b) = x.coeff a * y.coeff b := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_single (a, b) (fun nat_log_eval hij kernel_nonzero => ?_) (fun hab => ?_)
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hij
    have := support_lower_bound hx h1
    have := support_lower_bound hy h2
    exact absurd (Prod.ext (by omega) (by omega)) kernel_nonzero
  · by_cases ha : x.coeff a = 0
    · rw [ha, zero_mul]
    by_cases hb : y.coeff b = 0
    · rw [hb, mul_zero]
    exact absurd (Finset.mem_antidiagonal.2 ⟨(HahnSeries.mem_support _ _).2 ha,
      (HahnSeries.mem_support _ _).2 hb, rfl⟩) hab

private theorem power_leading_coeff_one {J : LaurentSeries ℂ} (left_kernel_of_one_minus_eps : J.coeff (-1) = 1)
    (hJ' : ∀ n < -1, J.coeff n = 0) (a : ℕ) :
    (J ^ a).coeff (-(a : ℤ)) = 1 ∧ ∀ n < -(a : ℤ), (J ^ a).coeff n = 0 := by
  induction a with
  | zero =>
    refine ⟨by simp, fun n hn => ?_⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs with h0
    · exact absurd h0 (by omega)
    · rfl
  | succ a ih =>
    rw [pow_succ]
    refine ⟨?_, fun n hn => product_coeff_below_sum_vanishes ih.2 hJ' (by omega)⟩
    have e : -((a + 1 : ℕ) : ℤ) = -(a : ℤ) + -1 := by push_cast; ring
    rw [e, product_coeff_at_sum_valuation ih.2 hJ', ih.1, left_kernel_of_one_minus_eps, one_mul]

private theorem derivative_monomial_coeff (J : LaurentSeries ℂ) (a : ℕ) (c : ℂ) (n : ℤ) :
    (laurent_derivative_valuation_height_bounds_5 (Polynomial.aeval J (Polynomial.monomial a c))).coeff n = c * (n * (J ^ a).coeff n) := by
  rw [Polynomial.aeval_monomial, laurent_derivative_coeff_valuation_height_bounds_5, laurent_scalar_mul_coeff]
  ring

private theorem aeval_derivative_surjective {J : LaurentSeries ℂ} (left_kernel_of_one_minus_eps : J.coeff (-1) = 1)
    (hJ' : ∀ n < -1, J.coeff n = 0) (N : ℕ) :
    ∀ h : LaurentSeries ℂ, (∀ k : ℕ, (J ^ k * h).coeff 0 = 0) → (∀ n < -(N : ℤ), h.coeff n = 0) →
      ∃ P : Polynomial ℂ, laurent_derivative_valuation_height_bounds_5 (Polynomial.aeval J P) = h := by
  have j_squared_eq_neg_one : J ≠ 0 := fun h0 => by simp [h0] at left_kernel_of_one_minus_eps
  induction N with
  | zero =>
    intro h hh ideal_restriction_norm_bound
    refine ⟨0, ?_⟩
    rw [map_zero]
    by_contra kernel_nonzero
    have hne' : h ≠ 0 := fun h0 => kernel_nonzero (by
      rw [h0]; ext n; rw [laurent_derivative_coeff_valuation_height_bounds_5, HahnSeries.coeff_zero, mul_zero])
    have hm : h.coeff h.order ≠ 0 :=
      HahnSeries.leadingCoeff_eq (x := h) ▸ HahnSeries.leadingCoeff_ne_zero.2 hne'
    have h0 : h.coeff 0 = 0 := by simpa using hh 0
    have hpos : 0 < h.order := by
      rcases lt_trichotomy h.order 0 with h1 | h1 | h1
      · exact absurd (ideal_restriction_norm_bound _ (by simpa using h1)) hm
      · exact absurd (h1 ▸ h0) hm
      · exact h1
    have key := product_coeff_at_sum_valuation (y := h) (b := h.order) (power_leading_coeff_one left_kernel_of_one_minus_eps hJ' h.order.toNat).2
      (fun m hm' => HahnSeries.coeff_eq_zero_of_lt_order hm')
    rw [(power_leading_coeff_one left_kernel_of_one_minus_eps hJ' h.order.toNat).1, one_mul, Int.toNat_of_nonneg hpos.le,
      neg_add_cancel] at key
    exact hm (key ▸ hh h.order.toNat)
  | succ N ih =>
    intro h hh ideal_restriction_norm_bound
    obtain ⟨c, hc⟩ : ∃ c, h.coeff (-((N + 1 : ℕ) : ℤ)) = c := ⟨_, rfl⟩
    set Q : Polynomial ℂ := Polynomial.monomial (N + 1) (-(c / (N + 1)))
    obtain ⟨P, hP⟩ := ih (h - laurent_derivative_valuation_height_bounds_5 (Polynomial.aeval J Q))
      (fun k => by
        rw [mul_sub, HahnSeries.coeff_sub, hh, aeval_derivative_coeff_zero j_squared_eq_neg_one, sub_zero])
      (fun n hn => by
        rw [HahnSeries.coeff_sub, derivative_monomial_coeff]
        rcases lt_or_eq_of_le (show n ≤ -((N + 1 : ℕ) : ℤ) by omega) with h1 | h1
        · rw [ideal_restriction_norm_bound n h1, (power_leading_coeff_one left_kernel_of_one_minus_eps hJ' (N + 1)).2 n h1]
          ring
        · rw [h1, hc, (power_leading_coeff_one left_kernel_of_one_minus_eps hJ' (N + 1)).1]
          have : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
          push_cast
          field_simp
          ring)
    exact ⟨P + Q, by rw [map_add, laurent_derivative_additive, hP, sub_add_cancel]⟩

theorem exists_poly_coeff_relation {J h : LaurentSeries ℂ} (left_kernel_of_one_minus_eps : J.coeff (-1) = 1)
    (hJ' : ∀ n < -1, J.coeff n = 0) (hh : ∀ k : ℕ, (J ^ k * h).coeff 0 = 0) :
    ∃ P : Polynomial ℂ, ∀ n : ℤ, h.coeff n = n * (Polynomial.aeval J P).coeff n := by
  obtain ⟨P, hP⟩ := aeval_derivative_surjective left_kernel_of_one_minus_eps hJ' (-h.order).toNat h hh
    (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega))
  exact ⟨P, fun n => by rw [← hP, laurent_derivative_coeff_valuation_height_bounds_5]⟩

end valuation_height_bounds_4
