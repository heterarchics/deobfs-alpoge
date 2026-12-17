module
public import Proofs.weighted_local_contributions

@[expose] public section

open Polynomial
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.polynomial_degree_bounds

variable {k : Type} [Field k] {ι : Type}

def unit_avoidance_subset (b : OnePoint k) (D : ℕ) (q : k[X]) : k[X] := b.elim (reflect D q) fun c => q.comp (X + C c)
def linear_combination_of_evaluations (b : OnePoint k) : k[X] := b.elim 1 fun c => X - C c
def weight_polynomial_polynomial_degree_bounds_3 (b : OnePoint k) (e : ℕ) : k[X] := b.elim (X ^ e) fun _ => 1
def divisibility_at_point (b : OnePoint k) (D m : ℕ) (q : k[X]) : Prop := X ^ m ∣ unit_avoidance_subset b D q

theorem reflect_or_translate_at_infinity (D : ℕ) (q : k[X]) : unit_avoidance_subset OnePoint.infty D q = reflect D q := rfl
theorem reflect_or_translate_at_finite (c : k) (D : ℕ) (q : k[X]) : unit_avoidance_subset (c : OnePoint k) D q = q.comp (X + C c) := rfl
theorem linear_factor_at_infinity : linear_combination_of_evaluations (OnePoint.infty : OnePoint k) = 1 := rfl
theorem linear_factor_at_finite (c : k) : linear_combination_of_evaluations (c : OnePoint k) = X - C c := rfl

theorem trunc_zero (b : OnePoint k) (D : ℕ) : unit_avoidance_subset b D (0 : k[X]) = 0 := by
  induction b using OnePoint.rec <;> simp only [reflect_or_translate_at_infinity, reflect_or_translate_at_finite, reflect_zero, zero_comp]

theorem trunc_sub_x (b : OnePoint k) (D : ℕ) (p q : k[X]) : unit_avoidance_subset b D (p - q) = unit_avoidance_subset b D p - unit_avoidance_subset b D q := by
  induction b using OnePoint.rec <;> simp only [reflect_or_translate_at_infinity, reflect_or_translate_at_finite, reflect_sub, sub_comp]

theorem trunc_C_mul_x (b : OnePoint k) (D : ℕ) (a : k) (q : k[X]) : unit_avoidance_subset b D (C a * q) = C a * unit_avoidance_subset b D q := by
  induction b using OnePoint.rec <;>
    simp only [reflect_or_translate_at_infinity, reflect_or_translate_at_finite, reflect_C_mul, mul_comp, C_comp]

theorem trunc_mul (b : OnePoint k) {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    unit_avoidance_subset b (D + E) (p * q) = unit_avoidance_subset b D p * unit_avoidance_subset b E q := by
  induction b using OnePoint.rec <;> simp only [reflect_or_translate_at_infinity, reflect_or_translate_at_finite, reflect_mul p q hp hq, mul_comp]

theorem trunc_one_x (b : OnePoint k) : unit_avoidance_subset b 0 (1 : k[X]) = 1 := by
  induction b using OnePoint.rec <;> simp only [reflect_or_translate_at_infinity, reflect_or_translate_at_finite, reflect_one, pow_zero, one_comp]

theorem trunc_pow_linear (b : OnePoint k) {p : k[X]} (hp : p.natDegree ≤ 1) (m : ℕ) :
    unit_avoidance_subset b m (p ^ m) = unit_avoidance_subset b 1 p ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, trunc_one_x]
  | succ m ih =>
    rw [pow_succ, pow_succ, trunc_mul b (natDegree_pow_le_of_le m hp |>.trans (by rw [mul_one])) hp, ih]

theorem monic_polynomial_degree_bounds_3 (b : OnePoint k) : (linear_combination_of_evaluations b).Monic := by
  induction b using OnePoint.rec <;> [exact monic_one; exact monic_X_sub_C _]

theorem natDegree_le_one_polynomial_degree_bounds_3 (b : OnePoint k) : (linear_combination_of_evaluations b).natDegree ≤ 1 := by
  induction b using OnePoint.rec <;>
    simp only [linear_factor_at_infinity, linear_factor_at_finite, natDegree_one, natDegree_X_sub_C, zero_le_one, le_refl]

theorem pow_natDegree_le (b : OnePoint k) (m : ℕ) : (linear_combination_of_evaluations b ^ m).natDegree ≤ m := by
  simpa using natDegree_pow_le_of_le m (natDegree_le_one_polynomial_degree_bounds_3 b)

theorem trunc_one_eq_X (b : OnePoint k) : unit_avoidance_subset b 1 (linear_combination_of_evaluations b) = X := by
  induction b using OnePoint.rec <;>
    simp only [linear_factor_at_infinity, linear_factor_at_finite, reflect_or_translate_at_infinity, reflect_or_translate_at_finite, reflect_one, pow_one, sub_comp, X_comp, C_comp,
      add_sub_cancel_right]

theorem natDegree_le_polynomial_degree_bounds_3 (b : OnePoint k) (e : ℕ) : (weight_polynomial_polynomial_degree_bounds_3 b e).natDegree ≤ e := by
  induction b using OnePoint.rec <;>
    [exact natDegree_X_pow_le e; exact (natDegree_one (R := k)).trans_le (Nat.zero_le e)]

theorem b_e_eval_eq_one (b : OnePoint k) (e : ℕ) : unit_avoidance_subset b e (weight_polynomial_polynomial_degree_bounds_3 b e) = 1 := by
  induction b using OnePoint.rec with
  | infty =>
    show reflect e (X ^ e) = 1
    rw [reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]
  | coe c => exact one_comp

theorem is_coprime_X {b b' : OnePoint k} (h : b ≠ b') : IsCoprime X (unit_avoidance_subset b' 1 (linear_combination_of_evaluations b)) := by
  induction b using OnePoint.rec with
  | infty =>
    induction b' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe c' => rw [linear_factor_at_infinity, reflect_or_translate_at_finite, one_comp]; exact isCoprime_one_right
  | coe c =>
    induction b' using OnePoint.rec with
    | infty =>
      have hX : reflect 1 (X : k[X]) = 1 := by
        rw [← pow_one (X : k[X]), reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]
      rw [linear_factor_at_finite, reflect_or_translate_at_infinity, reflect_sub, reflect_C, hX]
      exact ⟨C c, 1, by ring⟩
    | coe c' =>
      have hd : c' - c ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      rw [linear_factor_at_finite, reflect_or_translate_at_finite, sub_comp, X_comp, C_comp]
      refine ⟨-C (c' - c)⁻¹, C (c' - c)⁻¹, ?_⟩
      have e : -C (c' - c)⁻¹ * X + C (c' - c)⁻¹ * (X + C c' - C c) = C ((c' - c)⁻¹ * (c' - c)) := by
        simp only [C_mul, C_sub]; ring
      rw [e, inv_mul_cancel₀ hd, C_1]

theorem zero_degree (b : OnePoint k) (D : ℕ) (q : k[X]) : divisibility_at_point b D 0 q := by
  rw [divisibility_at_point, pow_zero]; exact one_dvd _

theorem zero_poly_polynomial_degree_bounds_3 (b : OnePoint k) (D m : ℕ) : divisibility_at_point b D m (0 : k[X]) := by
  rw [divisibility_at_point, trunc_zero]; exact dvd_zero _

theorem divisibility_at_point.mono {b : OnePoint k} {D m m' : ℕ} {q : k[X]} (h : divisibility_at_point b D m q) (hm : m' ≤ m) :
    divisibility_at_point b D m' q :=
  (pow_dvd_pow X hm).trans h

theorem divisibility_at_point.sub_2 {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : divisibility_at_point b D m p) (hq : divisibility_at_point b D m q) :
    divisibility_at_point b D m (p - q) := by
  rw [divisibility_at_point, trunc_sub_x]; exact dvd_sub hp hq

theorem divisibility_at_point.degree_bound_smul {b : OnePoint k} {D m : ℕ} {q : k[X]} (a : k) (hq : divisibility_at_point b D m q) : divisibility_at_point b D m (C a * q) := by
  rw [divisibility_at_point, trunc_C_mul_x]; exact hq.mul_left _

theorem divisibility_at_point.mul {b : OnePoint k} {D E m m' : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : divisibility_at_point b D m p) (hq : divisibility_at_point b E m' q) : divisibility_at_point b (D + E) (m + m') (p * q) := by
  rw [divisibility_at_point, trunc_mul b dp dq, pow_add]; exact mul_dvd_mul hp hq

theorem uniformizer_pow_valuation_ge (b : OnePoint k) (m : ℕ) : divisibility_at_point b m m (linear_combination_of_evaluations b ^ m) := by
  rw [divisibility_at_point, trunc_pow_linear b (natDegree_le_one_polynomial_degree_bounds_3 b), trunc_one_eq_X]

private theorem infty_eq_degree_complement (D : ℕ) (q : k[X]) : neg_log_valuation OnePoint.infty D q = D - q.natDegree := rfl
private theorem finite_eq_root_multiplicity (c : k) (D : ℕ) (q : k[X]) : neg_log_valuation (c : OnePoint k) D q = rootMultiplicity c q := rfl
private theorem comp_dvd_comp {p q : k[X]} (r : k[X]) (h : p ∣ q) : p.comp r ∣ q.comp r := by
  obtain ⟨s, rfl⟩ := h; exact ⟨s.comp r, mul_comp p s r⟩

theorem iff_le_polynomial_degree_bounds_3 {b : OnePoint k} {D m : ℕ} {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) :
    divisibility_at_point b D m q ↔ m ≤ neg_log_valuation b D q := by
  induction b using OnePoint.rec with
  | infty =>
    rw [divisibility_at_point, reflect_or_translate_at_infinity, infty_eq_degree_complement, X_pow_dvd_iff]
    constructor
    · intro H
      by_contra hlt
      have h1 := H (D - q.natDegree) (by omega)
      rw [coeff_reflect, revAt_le (by omega), Nat.sub_sub_self hq] at h1
      exact h0 (leadingCoeff_eq_zero.1 h1)
    · intro H d hd
      rw [coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | coe c =>
    rw [divisibility_at_point, reflect_or_translate_at_finite, finite_eq_root_multiplicity, le_rootMultiplicity_iff h0]
    constructor
    · intro H
      have h1 := comp_dvd_comp (X - C c) H
      simpa [comp_assoc, X_pow_comp] using h1
    · intro H
      have h1 := comp_dvd_comp (X + C c) H
      simpa [pow_comp] using h1

theorem iff_zero_or_le {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) :
    divisibility_at_point b D m q ↔ q = 0 ∨ m ≤ neg_log_valuation b D q := by
  by_cases h0 : q = 0
  · subst h0; simp only [true_or, iff_true]; exact zero_poly_polynomial_degree_bounds_3 b D m
  · simp only [h0, false_or]; exact iff_le_polynomial_degree_bounds_3 h0 hq

theorem mul_polynomial_degree_bounds_3_4 (b : OnePoint k) {D E : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : p ≠ 0) (hq : q ≠ 0) : neg_log_valuation b (D + E) (p * q) = neg_log_valuation b D p + neg_log_valuation b E q := by
  induction b using OnePoint.rec <;>
    simp only [infty_eq_degree_complement, finite_eq_root_multiplicity, natDegree_mul hp hq, rootMultiplicity_mul (mul_ne_zero hp hq)]
  omega

theorem divisibility_at_point.exists_scalar_reduce {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : divisibility_at_point b D m p) (hq : divisibility_at_point b D m q)
    (hp' : ¬ divisibility_at_point b D (m + 1) p) : ∃ a : k, divisibility_at_point b D (m + 1) (q - C a * p) := by
  obtain ⟨p', term_soudpy⟩ := hp
  obtain ⟨q', eq⟩ := hq
  have h0 : p'.coeff 0 ≠ 0 := fun h => hp' (by rw [divisibility_at_point, term_soudpy, pow_succ]; exact mul_dvd_mul_left _ (X_dvd_iff.2 h))
  refine ⟨q'.coeff 0 / p'.coeff 0, ?_⟩
  have hx : X ∣ q' - C (q'.coeff 0 / p'.coeff 0) * p' := by
    rw [X_dvd_iff, coeff_sub, coeff_C_mul, div_mul_cancel₀ _ h0, sub_self]
  rw [divisibility_at_point, trunc_sub_x, trunc_C_mul_x, term_soudpy, eq, pow_succ,
    show X ^ m * q' - C (q'.coeff 0 / p'.coeff 0) * (X ^ m * p') =
      X ^ m * (q' - C (q'.coeff 0 / p'.coeff 0) * p') by ring]
  exact mul_dvd_mul_left _ hx

theorem divisibility_at_point.factorization_polynomial_degree_bounds_3 {b : OnePoint k} {D m : ℕ} {q : k[X]} (h : divisibility_at_point b D m q) (h0 : q ≠ 0)
    (hq : q.natDegree ≤ D) : ∃ (e : ℕ) (r : k[X]), D = m + e ∧ r.natDegree ≤ e ∧ q = linear_combination_of_evaluations b ^ m * r := by
  have hm := (iff_le_polynomial_degree_bounds_3 h0 hq).1 h
  induction b using OnePoint.rec with
  | infty =>
    rw [infty_eq_degree_complement] at hm
    exact ⟨D - m, q, by omega, by omega, by rw [linear_factor_at_infinity, one_pow, one_mul]⟩
  | coe c =>
    rw [finite_eq_root_multiplicity, le_rootMultiplicity_iff h0] at hm
    obtain ⟨r, rfl⟩ := hm
    have hr : r ≠ 0 := right_ne_zero_of_mul h0
    have hd := natDegree_mul (pow_ne_zero m (X_sub_C_ne_zero c)) hr
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hd
    exact ⟨D - m, r, by omega, by omega, by rw [linear_factor_at_finite]⟩

theorem divisibility_at_point.vanishing_degree_reduction {b b' : OnePoint k} (hb : b ≠ b') {m e m' : ℕ} {r : k[X]} (hr : r.natDegree ≤ e)
    (h : divisibility_at_point b' (m + e) m' (linear_combination_of_evaluations b ^ m * r)) : divisibility_at_point b' e m' r := by
  rw [divisibility_at_point, trunc_mul b' (pow_natDegree_le b m) hr, trunc_pow_linear b' (natDegree_le_one_polynomial_degree_bounds_3 b)] at h
  exact ((is_coprime_X hb).pow).dvd_of_dvd_mul_left h

def product_of_local_factors_polynomial_degree_bounds_3 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] := ∏ v ∈ N, linear_combination_of_evaluations (b v) ^ m v

theorem product_polynomial_nonzero (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : product_of_local_factors_polynomial_degree_bounds_3 m N b ≠ 0 := by
  exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (monic_polynomial_degree_bounds_3 (b v)).ne_zero

theorem product_polynomial_degree_bound_polynomial_degree_bounds_3 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    (product_of_local_factors_polynomial_degree_bounds_3 m N b).natDegree ≤ ∑ v ∈ N, m v := by
  exact le_trans (natDegree_prod_le N _) (Finset.sum_le_sum fun v _ => pow_natDegree_le (b v) (m v))

theorem product_polynomial_doubling_exponents (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    product_of_local_factors_polynomial_degree_bounds_3 (fun v => 2 * n v) N b = arithmetic_polynomial n N b := by
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => exact one_pow _
  | coe c => rfl

theorem product_polynomial_vanishes_at_factor (m : ι → ℕ) {N : Finset ι} (b : ι → OnePoint k) {v : ι} (boolean_component_weight : v ∈ N) :
    divisibility_at_point (b v) (∑ w ∈ N, m w) (m v) (product_of_local_factors_polynomial_degree_bounds_3 m N b) := by
  classical
  have h := divisibility_at_point.mul (pow_natDegree_le (b v) (m v)) (product_polynomial_degree_bound_polynomial_degree_bounds_3 m (N.erase v) b) (uniformizer_pow_valuation_ge (b v) (m v))
    (zero_degree (b v) _ (product_of_local_factors_polynomial_degree_bounds_3 m (N.erase v) b))
  rwa [add_zero, Finset.add_sum_erase N m boolean_component_weight, product_of_local_factors_polynomial_degree_bounds_3, Finset.mul_prod_erase N (fun w => linear_combination_of_evaluations (b w) ^ m w) boolean_component_weight] at h

theorem product_polynomial_factorization (m : ι → ℕ) (b : ι → OnePoint k) (N : Finset ι) (hb : Set.InjOn b N) {D : ℕ}
    {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) (h : ∀ v ∈ N, divisibility_at_point (b v) D (m v) q) :
    ∃ (e : ℕ) (r : k[X]), D = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧ q = product_of_local_factors_polynomial_degree_bounds_3 m N b * r := by
  classical
  induction N using Finset.induction_on generalizing D q with
  | empty => exact ⟨D, q, by simp, hq, by simp [product_of_local_factors_polynomial_degree_bounds_3]⟩
  | insert a s ha ih =>
    obtain ⟨e1, r1, hD, hr1, rfl⟩ := (h a (Finset.mem_insert_self a s)).factorization_polynomial_degree_bounds_3 h0 hq
    have hb' : Set.InjOn b s := hb.mono (by simp)
    have h1 : ∀ w ∈ s, divisibility_at_point (b w) e1 (m w) r1 := fun w hw => by
      have kernel_nonzero : b a ≠ b w := fun e => ha (by
        rw [hb (by simp) (by simp [hw]) e]; exact hw)
      have := h w (Finset.mem_insert_of_mem hw)
      rw [hD] at this
      exact divisibility_at_point.vanishing_degree_reduction kernel_nonzero hr1 this
    obtain ⟨e, r, he, hr, rfl⟩ := ih hb' (right_ne_zero_of_mul h0) hr1 h1
    refine ⟨e, r, by rw [Finset.sum_insert ha]; omega, hr, ?_⟩
    simp only [product_of_local_factors_polynomial_degree_bounds_3, Finset.prod_insert ha, mul_assoc]

end entropy_decomposition_determinant.probabilistic_independence_bounds.polynomial_degree_bounds
