module

public import Proofs.local_deficiency_weighted

@[expose] public section

open Polynomial
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.polynomial_degree_bounds

variable {k : Type} [Field k] {ι : Type}

def center_subring (b : OnePoint k) (D : ℕ) (q : k[X]) : k[X] := b.elim (reflect D q) fun c => q.comp (X + C c)
def valuation_eventually_max (b : OnePoint k) : k[X] := b.elim 1 fun c => X - C c
def weight_polynomial_polynomial_degree_bounds_3 (b : OnePoint k) (e : ℕ) : k[X] := b.elim (X ^ e) fun _ => 1
def divisibility_at_point (b : OnePoint k) (D m : ℕ) (q : k[X]) : Prop := X ^ m ∣ center_subring b D q

theorem reflect_or_translate_at_infinity (D : ℕ) (q : k[X]) : center_subring OnePoint.infty D q = reflect D q := rfl
theorem reflect_or_translate_at_finite (c : k) (D : ℕ) (q : k[X]) : center_subring (c : OnePoint k) D q = q.comp (X + C c) := rfl
theorem linear_factor_at_infinity : valuation_eventually_max (OnePoint.infty : OnePoint k) = 1 := rfl
theorem linear_factor_at_finite (c : k) : valuation_eventually_max (c : OnePoint k) = X - C c := rfl

theorem reflect_or_translate_zero (b : OnePoint k) (D : ℕ) : center_subring b D (0 : k[X]) = 0 := by
  induction b using OnePoint.rec with
  | infty => simp [reflect_or_translate_at_infinity]
  | coe c => simp [reflect_or_translate_at_finite]

theorem reflect_or_translate_sub (b : OnePoint k) (D : ℕ) (p q : k[X]) : center_subring b D (p - q) = center_subring b D p - center_subring b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [reflect_or_translate_at_infinity, reflect_sub]
  | coe c => simp only [reflect_or_translate_at_finite, sub_comp]

theorem reflect_or_translate_smul (b : OnePoint k) (D : ℕ) (a : k) (q : k[X]) : center_subring b D (C a * q) = C a * center_subring b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [reflect_or_translate_at_infinity, reflect_C_mul]
  | coe c => simp only [reflect_or_translate_at_finite, mul_comp, C_comp]

theorem reflect_or_translate_mul (b : OnePoint k) {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    center_subring b (D + E) (p * q) = center_subring b D p * center_subring b E q := by
  induction b using OnePoint.rec with
  | infty => exact reflect_mul p q hp hq
  | coe c => simp only [reflect_or_translate_at_finite, mul_comp]

theorem reflect_or_translate_one (b : OnePoint k) : center_subring b 0 (1 : k[X]) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [reflect_or_translate_at_infinity]
  | coe c => simp [reflect_or_translate_at_finite]

theorem reflect_or_translate_pow_linear (b : OnePoint k) {p : k[X]} (hp : p.natDegree ≤ 1) (m : ℕ) :
    center_subring b m (p ^ m) = center_subring b 1 p ^ m := by
  induction m with
  | zero => simp [reflect_or_translate_one]
  | succ m ih =>
    have hm : (p ^ m).natDegree ≤ m := natDegree_pow_le.trans (by nlinarith)
    rw [pow_succ, reflect_or_translate_mul b hm hp, ih, pow_succ]

theorem linear_factor_at_point_is_monic (b : OnePoint k) : (valuation_eventually_max b).Monic := by
  induction b using OnePoint.rec with
  | infty => exact monic_one
  | coe c => exact monic_X_sub_C c

theorem uniformizer_nat_degree_le_one (b : OnePoint k) : (valuation_eventually_max b).natDegree ≤ 1 := by
  induction b using OnePoint.rec with
  | infty => simp [linear_factor_at_infinity]
  | coe c => simp [linear_factor_at_finite]

theorem uniformizer_pow_nat_degree_le (b : OnePoint k) (m : ℕ) : (valuation_eventually_max b ^ m).natDegree ≤ m :=
  natDegree_pow_le.trans (by have := uniformizer_nat_degree_le_one b; nlinarith)

theorem one_uniformizer_eq_X (b : OnePoint k) : center_subring b 1 (valuation_eventually_max b) = X := by
  induction b using OnePoint.rec with
  | infty => simp [reflect_or_translate_at_infinity, linear_factor_at_infinity]
  | coe c => simp [reflect_or_translate_at_finite, linear_factor_at_finite]

theorem taylor_coeff_nat_degree_le (b : OnePoint k) (e : ℕ) : (weight_polynomial_polynomial_degree_bounds_3 b e).natDegree ≤ e := by
  induction b using OnePoint.rec with
  | infty => simp [weight_polynomial_polynomial_degree_bounds_3]
  | coe c => simp [weight_polynomial_polynomial_degree_bounds_3]

theorem e_coeff_eq_one (b : OnePoint k) (e : ℕ) : center_subring b e (weight_polynomial_polynomial_degree_bounds_3 b e) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [reflect_or_translate_at_infinity, weight_polynomial_polynomial_degree_bounds_3, reflect_monomial]
  | coe c => simp [reflect_or_translate_at_finite, weight_polynomial_polynomial_degree_bounds_3]

theorem distinct_points_coprime {b b' : OnePoint k} (h : b ≠ b') : IsCoprime X (center_subring b' 1 (valuation_eventually_max b)) := by
  rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff]
  induction b using OnePoint.rec with
  | infty =>
    induction b' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe c' => simp [reflect_or_translate_at_finite, linear_factor_at_infinity]
  | coe c =>
    induction b' using OnePoint.rec with
    | infty => simp [reflect_or_translate_at_infinity, linear_factor_at_finite]
    | coe c' =>
      have hc : c' - c ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      simpa [reflect_or_translate_at_finite, linear_factor_at_finite] using hc

theorem valuation_ge_zero_of_any_poly (b : OnePoint k) (D : ℕ) (q : k[X]) : divisibility_at_point b D 0 q := by simp [divisibility_at_point]

theorem valuation_ge_zero_of_zero_poly (b : OnePoint k) (D m : ℕ) : divisibility_at_point b D m (0 : k[X]) := by simp [divisibility_at_point, reflect_or_translate_zero]

theorem divisibility_at_point.mono {b : OnePoint k} {D m m' : ℕ} {q : k[X]} (h : divisibility_at_point b D m q) (hm : m' ≤ m) : divisibility_at_point b D m' q :=
  (pow_dvd_pow X hm).trans h

theorem divisibility_at_point.sub_2 {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : divisibility_at_point b D m p) (hq : divisibility_at_point b D m q) :
    divisibility_at_point b D m (p - q) := by
  rw [divisibility_at_point, reflect_or_translate_sub]
  exact dvd_sub hp hq

theorem divisibility_at_point.degree_bound_smul {b : OnePoint k} {D m : ℕ} {q : k[X]} (a : k) (hq : divisibility_at_point b D m q) : divisibility_at_point b D m (C a * q) := by
  rw [divisibility_at_point, reflect_or_translate_smul]
  exact Dvd.dvd.mul_left hq _

theorem divisibility_at_point.mul {b : OnePoint k} {D E m m' : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : divisibility_at_point b D m p) (hq : divisibility_at_point b E m' q) : divisibility_at_point b (D + E) (m + m') (p * q) := by
  rw [divisibility_at_point, reflect_or_translate_mul b dp dq, pow_add]
  exact mul_dvd_mul hp hq

theorem uniformizer_pow_valuation_ge (b : OnePoint k) (m : ℕ) : divisibility_at_point b m m (valuation_eventually_max b ^ m) := by
  rw [divisibility_at_point, reflect_or_translate_pow_linear b (uniformizer_nat_degree_le_one b), one_uniformizer_eq_X]

theorem valuation_ge_iff_le_valuation {b : OnePoint k} {D m : ℕ} {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) :
    divisibility_at_point b D m q ↔ m ≤ local_deficiency b D q := by
  induction b using OnePoint.rec with
  | infty =>
    change X ^ m ∣ reflect D q ↔ m ≤ D - q.natDegree
    rw [X_pow_dvd_iff]
    constructor
    · intro h
      by_contra hm
      have hc := h (D - q.natDegree) (by omega)
      rw [coeff_reflect, revAt_le (by omega), Nat.sub_sub_self hq] at hc
      exact h0 (leadingCoeff_eq_zero.1 hc)
    · intro h j hj
      rw [coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | coe c =>
    change X ^ m ∣ q.comp (X + C c) ↔ m ≤ rootMultiplicity c q
    rw [le_rootMultiplicity_iff h0, X_sub_C_pow_dvd_iff]

theorem relation_iff_vanishing {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) :
    divisibility_at_point b D m q ↔ q = 0 ∨ m ≤ local_deficiency b D q := by
  by_cases h0 : q = 0
  · simp [h0, valuation_ge_zero_of_zero_poly]
  · simp [h0, valuation_ge_iff_le_valuation h0 hq]

theorem valuation_mul_additive_polynomial_degree_bounds_3 (b : OnePoint k) {D E : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : p ≠ 0) (hq : q ≠ 0) : local_deficiency b (D + E) (p * q) = local_deficiency b D p + local_deficiency b E q := by
  induction b using OnePoint.rec with
  | infty =>
    change D + E - (p * q).natDegree = D - p.natDegree + (E - q.natDegree)
    rw [natDegree_mul hp hq]
    omega
  | coe c => exact rootMultiplicity_mul (mul_ne_zero hp hq)

theorem divisibility_at_point.divisibility_subtraction_step {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : divisibility_at_point b D m p) (hq : divisibility_at_point b D m q)
    (hp' : ¬ divisibility_at_point b D (m + 1) p) : ∃ a : k, divisibility_at_point b D (m + 1) (q - C a * p) := by
  obtain ⟨p₁, poly_range_in_domain⟩ := hp
  obtain ⟨q₁, eq⟩ := hq
  have h1 : p₁.coeff 0 ≠ 0 := fun h => hp' (by
    rw [divisibility_at_point, poly_range_in_domain, pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.2 h))
  refine ⟨q₁.coeff 0 / p₁.coeff 0, ?_⟩
  rw [divisibility_at_point, reflect_or_translate_sub, reflect_or_translate_smul, poly_range_in_domain, eq, pow_succ, mul_left_comm, ← mul_sub]
  refine mul_dvd_mul_left _ (X_dvd_iff.2 ?_)
  rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ h1, sub_self]

theorem divisibility_at_point.factor_out_exact_order {b : OnePoint k} {D m : ℕ} {q : k[X]} (h : divisibility_at_point b D m q) (h0 : q ≠ 0)
    (hq : q.natDegree ≤ D) : ∃ (e : ℕ) (r : k[X]), D = m + e ∧ r.natDegree ≤ e ∧ q = valuation_eventually_max b ^ m * r := by
  rw [valuation_ge_iff_le_valuation h0 hq] at h
  induction b using OnePoint.rec with
  | infty =>
    change m ≤ D - q.natDegree at h
    exact ⟨D - m, q, by omega, by omega, by simp [linear_factor_at_infinity]⟩
  | coe c =>
    obtain ⟨r, hr⟩ := (le_rootMultiplicity_iff h0).1 h
    have hr0 : r ≠ 0 := fun e => h0 (by rw [hr, e, mul_zero])
    have hd : q.natDegree = m + r.natDegree := by
      rw [hr, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) hr0, natDegree_pow, natDegree_X_sub_C, mul_one]
    exact ⟨D - m, r, by omega, by omega, hr⟩

theorem divisibility_at_point.order_transfer_between_points {b b' : OnePoint k} (hb : b ≠ b') {m e m' : ℕ} {r : k[X]} (hr : r.natDegree ≤ e)
    (h : divisibility_at_point b' (m + e) m' (valuation_eventually_max b ^ m * r)) : divisibility_at_point b' e m' r := by
  rw [divisibility_at_point, reflect_or_translate_mul b' (uniformizer_pow_nat_degree_le b m) hr, reflect_or_translate_pow_linear b' (uniformizer_nat_degree_le_one b)] at h
  exact (distinct_points_coprime hb).pow.dvd_of_dvd_mul_left h

def product_of_local_factors_polynomial_degree_bounds_3 (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] := ∏ v ∈ N, valuation_eventually_max (b v) ^ m v

theorem product_of_local_factors_ne_zero (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : product_of_local_factors_polynomial_degree_bounds_3 m N b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (linear_factor_at_point_is_monic (b v)).ne_zero

theorem product_of_local_factors_degree_bound (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    (product_of_local_factors_polynomial_degree_bounds_3 m N b).natDegree ≤ ∑ v ∈ N, m v :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => uniformizer_pow_nat_degree_le (b v) (m v))

theorem product_of_local_factors_doubling (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    product_of_local_factors_polynomial_degree_bounds_3 (fun v => 2 * n v) N b = rising_factorial_poly n N b := by
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp [linear_factor_at_infinity]
  | coe c => simp [linear_factor_at_finite]

theorem local_factor_divisibility (m : ι → ℕ) {N : Finset ι} (b : ι → OnePoint k) {v : ι} (frame_derivative_formula : v ∈ N) :
    divisibility_at_point (b v) (∑ w ∈ N, m w) (m v) (product_of_local_factors_polynomial_degree_bounds_3 m N b) := by
  classical
  rw [product_of_local_factors_polynomial_degree_bounds_3, ← Finset.mul_prod_erase N _ frame_derivative_formula, ← Finset.add_sum_erase N _ frame_derivative_formula]
  exact divisibility_at_point.mul (m' := 0) (uniformizer_pow_nat_degree_le _ _) (product_of_local_factors_degree_bound m (N.erase v) b) (uniformizer_pow_valuation_ge _ _)
    (valuation_ge_zero_of_any_poly _ _ _)

theorem multi_point_factorization (m : ι → ℕ) (b : ι → OnePoint k) (N : Finset ι) (hb : Set.InjOn b N) {D : ℕ}
    {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) (h : ∀ v ∈ N, divisibility_at_point (b v) D (m v) q) :
    ∃ (e : ℕ) (r : k[X]), D = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧ q = product_of_local_factors_polynomial_degree_bounds_3 m N b * r := by
  classical
  induction N using Finset.induction_on generalizing D q with
  | empty => exact ⟨D, q, by simp, hq, by simp [product_of_local_factors_polynomial_degree_bounds_3]⟩
  | insert v N frame_derivative_formula ih =>
    obtain ⟨e, r, rfl, hr, rfl⟩ := (h v (Finset.mem_insert_self v N)).factor_out_exact_order h0 hq
    have kernel_nonzero : ∀ w ∈ N, b v ≠ b w := fun w hw e =>
      frame_derivative_formula (hb (by simp) (by simp [hw]) e ▸ hw)
    obtain ⟨e', r', rfl, hr', rfl⟩ := ih (hb.mono (by simp)) (right_ne_zero_of_mul h0) hr
      fun w hw => (h w (Finset.mem_insert_of_mem hw)).order_transfer_between_points (kernel_nonzero w hw) hr
    refine ⟨e', r', by rw [Finset.sum_insert frame_derivative_formula, add_assoc], hr', ?_⟩
    rw [product_of_local_factors_polynomial_degree_bounds_3, product_of_local_factors_polynomial_degree_bounds_3, Finset.prod_insert frame_derivative_formula, mul_assoc]

end entropy_decomposition_determinant.probabilistic_independence_bounds.polynomial_degree_bounds
