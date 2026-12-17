module
public import Proofs.iterated_growth_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.derivation_valuation_main.hypothesis_bundle_discriminant_height_main
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open bounded_height_framework.height_bound_counting_lift

section Integral
variable {K : Type} [Field K] [CharZero K]

theorem isIntegral_trans_2 {R R' : Subalgebra ℚ K} (h : R ≤ R') {z : K} (hz : IsIntegral R z) :
    IsIntegral R' z := by
  obtain ⟨p, hp, hpz⟩ := hz
  exact ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, by rw [Polynomial.eval₂_map]; exact hpz⟩

theorem subalgebra_elem_is_integral {R : Subalgebra ℚ K} {r : K} (hr : r ∈ R) : IsIntegral R r :=
  isIntegral_algebraMap (x := (⟨r, hr⟩ : R))

theorem monic_poly_integral_root {R : Subalgebra ℚ K} {p : Polynomial K} (hp : p.Monic) (hc : ∀ n, p.coeff n ∈ R)
    {z : K} (hz : p.eval z = 0) : IsIntegral R z := by
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap R K) p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  exact ⟨q, hqm, by rw [← Polynomial.eval_map, hq, hz]⟩

theorem is_integral_mul_of_monic {R : Subalgebra ℚ K} {p : Polynomial K} (hp : p.Monic) {H : K} (hH : H ∈ R)
    (hc : ∀ n, H * p.coeff n ∈ R) {z : K} (hz : p.eval z = 0) : IsIntegral R (H * z) := by
  refine monic_poly_integral_root ((Polynomial.monic_scaleRoots_iff H).2 hp) (fun n => ?_) ?_
  · rw [Polynomial.coeff_scaleRoots]
    rcases lt_trichotomy n p.natDegree with h | rfl | h
    · obtain ⟨k, hk⟩ : ∃ k, p.natDegree - n = k + 1 := ⟨p.natDegree - n - 1, by omega⟩
      rw [hk, show p.coeff n * H ^ (k + 1) = H * p.coeff n * H ^ k by ring]
      exact mul_mem (hc n) (pow_mem hH k)
    · rw [hp.coeff_natDegree, Nat.sub_self, pow_zero, one_mul]
      exact one_mem R
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, zero_mul]
      exact zero_mem R
  · rw [Polynomial.scaleRoots_eval_mul, hz, mul_zero]

end Integral

section Deriv
variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

theorem derivative_of_poly_eval (p : Polynomial K) (x : K) : D (p.eval x) =
    ∑ n ∈ Finset.range (p.natDegree + 1), D (p.coeff n) * x ^ n + p.derivative.eval x * D x := by
  rw [Polynomial.eval_eq_sum_range (p := p), Polynomial.derivative_eval,
    Polynomial.sum_over_range _ (fun n => by simp), map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem log_derivative_product_rule_transcendence_degree_height_bounds {u v : K} (hu : u ≠ 0) (frame_derivative_formula : v ≠ 0) : D (u * v) / (u * v) = D u / u + D v / v := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem log_derivative_inv {u : K} (hu : u ≠ 0) : D u⁻¹ / u⁻¹ = -(D u / u) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

end Deriv

section Root
variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

theorem integral_derivative_quotient (degree_bound_eq_2 : integral_closure_under_division fun _ _ _ _ => True) {R : Subalgebra ℚ K} (hfg : R.FG)
    (hR : ∀ r ∈ R, IsIntegral R (D r)) {p q : Polynomial K} (hp : p.Monic) (hq : q.Monic)
    (hA : ∀ a, a ∈ p.coeffs ∨ a ∈ q.coeffs → (a ∈ R ∨ a⁻¹ ∈ R) ∧ IsIntegral R (D a / a)) {x : K} (hx : x ≠ 0)
    (hpx : p.eval x = 0) (hd : p.derivative.eval x ≠ 0) (q_pair : q.eval (x * p.derivative.eval x)⁻¹ = 0) :
    IsIntegral R (D x / x) := by
  classical
  set A := p.coeffs ∪ q.coeffs
  replace hA : ∀ a ∈ A, (a ∈ R ∨ a⁻¹ ∈ R) ∧ IsIntegral R (D a / a) := fun a ha => hA a (Finset.mem_union.1 ha)
  have h_poly_coeff_nonneg : ∀ a ∈ A, a ≠ 0 := by
    intro a ha
    rcases Finset.mem_union.1 ha with h | h <;>
    · obtain ⟨n, hn, rfl⟩ := Polynomial.mem_coeffs_iff.1 h
      exact Polynomial.mem_support_iff.1 hn
  set h : K → K := fun a => if a ∈ R then 1 else a⁻¹
  have hh : ∀ a ∈ A, h a ∈ R ∧ h a ≠ 0 ∧ IsIntegral R (D (h a) / h a) ∧ h a * a ∈ R := by
    intro a ha
    by_cases h_ceil_bound_2 : a ∈ R
    · rw [show h a = 1 by simp [h, h_ceil_bound_2], D.map_one_eq_zero, zero_div, one_mul]
      exact ⟨one_mem R, one_ne_zero, isIntegral_zero, h_ceil_bound_2⟩
    · rw [show h a = a⁻¹ by simp [h, h_ceil_bound_2]]
      refine ⟨(hA a ha).1.resolve_left h_ceil_bound_2, inv_ne_zero (h_poly_coeff_nonneg a ha), ?_, ?_⟩
      · rw [log_derivative_inv D (h_poly_coeff_nonneg a ha)]
        exact (hA a ha).2.neg
      · rw [inv_mul_cancel₀ (h_poly_coeff_nonneg a ha)]
        exact one_mem R
  set H := ∏ a ∈ A, h a
  have h_sigma_15 : H ∈ R := prod_mem fun a ha => (hh a ha).1
  have h_alg_indep_apply : H ≠ 0 := Finset.prod_ne_zero_iff.2 fun a ha => (hh a ha).2.1
  have h_divisor_exists_2 : IsIntegral R (D H / H) :=
    (Finset.prod_induction h (fun u => u ≠ 0 ∧ IsIntegral R (D u / u))
      (fun u v hu frame_derivative_formula => ⟨mul_ne_zero hu.1 frame_derivative_formula.1, by rw [log_derivative_product_rule_transcendence_degree_height_bounds D hu.1 frame_derivative_formula.1]; exact hu.2.add frame_derivative_formula.2⟩)
      ⟨one_ne_zero, by rw [D.map_one_eq_zero, zero_div]; exact isIntegral_zero⟩
      fun a ha => ⟨(hh a ha).2.1, (hh a ha).2.2.1⟩).2
  have h_analytic_on_nhd_2 : ∀ a ∈ A, H * a ∈ R := fun a ha => by
    rw [show H = ∏ b ∈ A, h b from rfl, ← Finset.mul_prod_erase A h ha, mul_right_comm]
    exact mul_mem (hh a ha).2.2.2 (prod_mem fun b hb => (hh b (Finset.mem_of_mem_erase hb)).1)
  have h_deg : ∀ r : Polynomial K, r.coeffs ⊆ A → ∀ n, H * r.coeff n ∈ R ∧ IsIntegral R (H * D (r.coeff n)) := by
    intro r hr n
    by_cases h0 : r.coeff n = 0
    · rw [h0, mul_zero, map_zero, mul_zero]
      exact ⟨zero_mem R, isIntegral_zero⟩
    · have ha := hr (Polynomial.coeff_mem_coeffs h0)
      refine ⟨h_analytic_on_nhd_2 _ ha, ?_⟩
      rw [show H * D (r.coeff n) = H * r.coeff n * (D (r.coeff n) / r.coeff n) by field_simp]
      exact (subalgebra_elem_is_integral (h_analytic_on_nhd_2 _ ha)).mul (hA _ ha).2
  have hp' := h_deg p Finset.subset_union_left
  have h_remaining_21 : IsIntegral R (H * x) := is_integral_mul_of_monic hp h_sigma_15 (fun n => (hp' n).1) hpx
  have h_second_component_24 : IsIntegral R (H * (x * p.derivative.eval x)⁻¹) :=
    is_integral_mul_of_monic hq h_sigma_15 (fun n => (h_deg q Finset.subset_union_right n).1) q_pair
  have hsum := derivative_of_poly_eval D p x
  rw [hpx, map_zero] at hsum
  set d := p.natDegree
  have key : H ^ (d + 2) * (D x / x) = -∑ n ∈ Finset.range (d + 1),
      H * D (p.coeff n) * (H * x) ^ n * (H * (x * p.derivative.eval x)⁻¹) * H ^ (d - n) := by
    have e : D x / x = -(∑ n ∈ Finset.range (d + 1), D (p.coeff n) * x ^ n) * (x * p.derivative.eval x)⁻¹ := by
      have hP : p.derivative.eval x * D x = -∑ n ∈ Finset.range (d + 1), D (p.coeff n) * x ^ n := by
        linear_combination -hsum
      rw [← hP]
      field_simp
    rw [e, neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum, neg_inj]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : n ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    rw [show d + 2 = n + 2 + (d - n) by omega]
    ring
  have hint : IsIntegral R (H ^ (d + 2) * (D x / x)) := by
    rw [key]
    exact (IsIntegral.sum _ fun n _ =>
      ((((hp' n).2.mul (h_remaining_21.pow n)).mul h_second_component_24).mul ((subalgebra_elem_is_integral h_sigma_15).pow _))).neg
  have halg : IsAlgebraic R x := IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero h_alg_indep_apply)
    (by exact isAlgebraic_algebraMap (⟨H, h_sigma_15⟩ : R)) h_remaining_21.isAlgebraic
  exact degree_bound_eq_2 K R D H x (d + 2) trivial hfg hR h_sigma_15 h_alg_indep_apply h_divisor_exists_2 halg hint

end Root

end bounded_height_framework.derivation_valuation_main.hypothesis_bundle_discriminant_height_main
