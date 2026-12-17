import Proofs.derivation_valuation_bounds_4

noncomputable section
namespace bounded_height_framework.valuation_geometric_conditions.derivation_valuation_bounds
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main Equiv

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {v : Valuation F Γ}
  {b : Fin 4 → F} {κ t : F}

section
variable {σ : Type} [SetLike σ F] [SubringClass σ F] {O : σ} (hD : ∀ g ∈ O, D g ∈ O) (hl : lam D b ∈ O)
  (ho : one_le_I1 D b ∈ O) (hκ : κ ∈ O) (h7 : (7 : F)⁻¹ ∈ O) (hw : wt b ∈ O)
include hD hl ho hκ h7 hw in
omit [CharZero F] in
theorem truncated_weighted_vector : main_test_function D b ∈ O ∧ monomial_product_eval_multilinear_expansion_and_weighted_bounds D b κ ∈ O := by
  have a1 := hD _ hl
  have a2 := hD _ ho
  simp only [main_test_function, monomial_product_eval_multilinear_expansion_and_weighted_bounds, test_polynomial, scaled_lambda, div_eq_mul_inv]
  exact ⟨by vr, by vr⟩
end

omit [CharZero F] in
theorem higher_power_membership {R : Subalgebra K F} [CharZero K] (hD : ∀ g ∈ R, D g ∈ R) (hb : ∀ i, b i ∈ R ∧ (b i)⁻¹ ∈ R)
    (hκ : κ ∈ R) : (one_le_I1 D b + κ) ^ 7 ∈ R ∧ ratio_to_the_seventh D b κ ∈ R ∧ main_test_function D b ∈ R ∧ monomial_product_eval_multilinear_expansion_and_weighted_bounds D b κ ∈ R := by
  have r : ∀ i j, b i / b j ∈ R := fun i j => div_eq_mul_inv (b i) _ ▸ mul_mem (hb i).1 (hb j).2
  have o : ∀ i j, derivative_ratio_valuation_dichotomy_main D (b i / b j) ∈ R := fun i j => by
    rw [derivative_ratio_valuation_dichotomy_main, div_eq_mul_inv (D _), inv_div]; exact mul_mem (hD _ (r i j)) (r j i)
  have a : (one_le_I1 D b + κ) ^ 7 ∈ R := pow_mem (add_mem (o 0 1) hκ) 7
  refine ⟨a, ?_, truncated_weighted_vector hD (o 1 3) (o 0 1) hκ (by simpa only [map_inv₀, map_ofNat] using R.algebraMap_mem (7 : K)⁻¹) ?_⟩
  · rw [ratio_to_the_seventh, div_eq_mul_inv (_ * _), inv_div]
    exact mul_mem (mul_mem (mul_mem (r 0 3) (r 1 3)) (r 3 2)) a
  · rw [wt, div_eq_mul_inv (_ ^ 2), ← inv_pow, inv_div]
    exact mul_mem (r 0 1) (mul_mem (pow_mem (r 1 3) 2) (pow_mem (r 3 2) 3))

variable (boolean_component_weight : theory_with_continuous_lub K v) (ht : valuation_int_part (v t) = 1) (hE : ∀ g ∈ v.valuationSubring, D g ∈ v.valuationSubring)
  (hb : ∀ i, b i ≠ 0) (hκ : κ ∈ v.valuationSubring)

include hE in
omit [CharZero F] in
theorem deriv_unit_valuation_subring {g : F} (h : v g = 1) : derivative_ratio_valuation_dichotomy_main D g ∈ v.valuationSubring := by
  rw [derivative_ratio_valuation_dichotomy_main, div_eq_mul_inv]; exact mul_mem (hE g h.le) (unit_valuation_inverse_in_subring h)

include boolean_component_weight ht hE hb hκ
omit [CharZero F] in
theorem valuation_bound_ratio_to_seventh_power (h2 : v (b 2 / b 3) = 1) (h : ∀ i, valuation_int_part (v (b i / b 3)) = 0 ∨ 7 ≤ valuation_int_part (v (b i / b 3))) :
    v (ratio_to_the_seventh D b κ) ≤ 1 := by
  have n := fun i => div_ne_zero (hb i) (hb 3)
  have p := fun i => derivative_element (E := D) boolean_component_weight ht hE (n i) (Int.toNat_of_nonneg (by have := h i; omega)).symm
  have le : ∀ i, v (b i / b 3) ≤ 1 := fun i => (valuation_le_one_iff_log_nonneg_valuation_geometric_conditions boolean_component_weight).2 (by have := h i; omega)
  have e : one_le_I1 D b = derivative_ratio_valuation_dichotomy_main D (b 0 / b 3) - derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) := by
    rw [one_le_I1, quotient_rule_derivation_valuation_bounds_3 (hb 0) (hb 1), quotient_rule_derivation_valuation_bounds_3 (hb 0) (hb 3), quotient_rule_derivation_valuation_bounds_3 (hb 1) (hb 3)]; ring
  have a : v (t * (one_le_I1 D b + κ)) ≤ 1 := by
    rw [e, mul_add, mul_sub]
    exact (add_mem (sub_mem (p 0).2.2.2.1 (p 1).2.2.2.1) (mul_mem (p 0).1.le hκ) : _ ∈ v.valuationSubring)
  have sigma_tendsto_at_top : ∀ i, 7 ≤ valuation_int_part (v (b i / b 3)) → v (b i / b 3) * v (one_le_I1 D b + κ) ^ 7 ≤ 1 := fun i z => by
    rw [(p i).2.1]
    refine (mul_le_mul' (pow_le_pow_of_le_one zero_le' (p i).1.le (show 7 ≤ _ by omega)) le_rfl).trans ?_
    rw [← mul_pow, ← map_mul]
    exact pow_le_one₀ zero_le' a
  rw [ratio_to_the_seventh, map_mul, map_div₀ v (_ * _), map_mul, map_pow, h2, div_one]
  rcases h 0 with z0 | z0
  · rw [mul_assoc]
    refine mul_le_one' (le 0) ((h 1).elim (fun derivation_pair_in_closure => mul_le_one' (le 1) (pow_le_one₀ zero_le' ?_)) (sigma_tendsto_at_top 1))
    rw [e]
    exact (add_mem (sub_mem (deriv_unit_valuation_subring hE (log_zero_implies_valuation_one boolean_component_weight (n 0) z0)) (deriv_unit_valuation_subring hE (log_zero_implies_valuation_one boolean_component_weight (n 1) derivation_pair_in_closure))) hκ :
      _ ∈ v.valuationSubring)
  · rw [mul_right_comm]
    exact mul_le_one' (sigma_tendsto_at_top 0 z0) (le 1)

theorem valuation_gap_conditional_implications (h1 : v (b 1 / b 3) = 1) (h2 : v (b 2 / b 3) = 1)
    (h : valuation_int_part (v (b 0 / b 1)) = 0 ∨ 7 ≤ valuation_int_part (v (b 0 / b 1))) : v (monomial_product_eval_multilinear_expansion_and_weighted_bounds D b κ) ≤ 1 ∧
    (v (monomial_product_eval_multilinear_expansion_and_weighted_bounds D b κ) = 1 → valuation_int_part (v (b 0 / b 1)) = 0 ∨ valuation_int_part (v (b 0 / b 1)) = 8) ∧
    (valuation_int_part (v (b 0 / b 1)) = 8 → v (lam D b) = 1 → (∃ c : K, v (b 1 / b 3 - algebraMap K F c) < 1) →
      v (test_polynomial D b 1 - scaled_lambda D b κ - lam_sq_over_56 D b) < v (lam_sq_over_56 D b)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, valuation_int_part (v (b 0 / b 1)) = m := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  have permuted_u_nonzero := div_ne_zero (hb 0) (hb 1)
  have l : lam D b ∈ v.valuationSubring := deriv_unit_valuation_subring hE h1
  have l' := hE _ l
  have seven_inverse_in_valuation_subring : (7 : F)⁻¹ ∈ v.valuationSubring := by simpa using nat_inverse_in_valuation_subring boolean_component_weight 7
  obtain ⟨a1, a2, a3⟩ := lead boolean_component_weight ht hE permuted_u_nonzero hm (X := test_polynomial D b 1 - scaled_lambda D b κ) l
    (show lam D b ^ 2 - D (lam D b) - 12 * 7⁻¹ * lam D b * κ ∈ _ by vr)
    (show -(6 * 7⁻¹ * lam D b * κ ^ 2) ∈ _ by vr) (by simp only [test_polynomial, scaled_lambda, one_le_I1]; ring) (by omega)
  have e : v (monomial_product_eval_multilinear_expansion_and_weighted_bounds D b κ) = v (b 0 / b 1 * (test_polynomial D b 1 - scaled_lambda D b κ) ^ 4) := by
    rw [monomial_product_eval_multilinear_expansion_and_weighted_bounds, wt, map_mul, map_mul, map_div₀ v (_ ^ 2), map_pow, map_pow v _ 3, h1, h2, map_mul]; simp
  rw [e, hm]
  refine ⟨a1, fun z => (Classical.em (m = 0)).imp (by omega) fun y => by have := a2 y z; omega, ?_⟩
  rintro chart_existence l1 ⟨c, hc⟩
  obtain rfl : m = 8 := by omega
  refine (a3 rfl (.inl ?_)).1
  have d1 : v (D (b 1 / b 3 - algebraMap K F c)) = 1 := by
    rw [lam, derivative_ratio_valuation_dichotomy_main, map_div₀, h1, div_one] at l1
    rwa [map_sub, D.map_algebraMap, sub_zero]
  generalize b 1 / b 3 - algebraMap K F c = s at hc d1
  have s0 : s ≠ 0 := fun z => by simp [z] at d1
  have t0 : t ≠ 0 := fun z => by simp [z, zero_valuation_int_part_algebraic_laws] at ht
  have approx_zero_diophantine_approximation_main_3 := (valuation_le_one_iff_log_nonneg_valuation_geometric_conditions boolean_component_weight).1 hc.le
  have s1 : valuation_int_part (v s) = 1 := by
    have p : v (t * derivative_ratio_valuation_dichotomy_main D s) ≤ 1 := (derivative_element (E := D) boolean_component_weight ht hE s0 (Int.toNat_of_nonneg approx_zero_diophantine_approximation_main_3).symm).2.2.2.1
    rw [derivative_ratio_valuation_dichotomy_main, map_mul, map_div₀, d1, mul_one_div, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 s0)),
      bounded_by_norm_times boolean_component_weight t0 s0, ht] at p
    have : valuation_int_part (v s) ≠ 0 := fun z => hc.ne (log_zero_implies_valuation_one boolean_component_weight s0 z)
    omega
  have f1 : v (b 0 / b 1 / s ^ 8) = 1 :=
    equal_weight_implies_quotient_weight_one (pow_ne_zero 8 s0) (by rw [map_pow]; exact (derivative_element (E := D) boolean_component_weight s1 hE permuted_u_nonzero hm).2.1)
  have c1 : ∀ n : ℕ, n ≠ 0 → v (n : F) = 1 := fun n z =>
    log_zero_implies_valuation_one boolean_component_weight (Nat.cast_ne_zero.2 z) (by simpa using boolean_component_weight.2 (n : K))
  have secondary_classification_result : v (8 * D s) = 1 := by rw [map_mul, d1, mul_one]; simpa using c1 8 (by norm_num)
  have v_at_56_eq_one : v 56 = 1 := by simpa using c1 56 (by norm_num)
  have group_span_via_action : v (s * derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) = 1 := by
    have : s * derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) = 8 * D s + s * derivative_ratio_valuation_dichotomy_main D (b 0 / b 1 / s ^ 8) := by
      rw [quotient_rule_derivation_valuation_bounds_3 permuted_u_nonzero (pow_ne_zero 8 s0), derivative_ratio_valuation_dichotomy_main, derivative_ratio_valuation_dichotomy_main, D.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; field_simp; ring
    rw [this, Valuation.map_add_eq_of_lt_left, secondary_classification_result]
    rw [secondary_classification_result, map_mul]
    exact (drop rfl (deriv_unit_valuation_subring hE f1)).trans_lt hc
  rw [show b 0 / b 1 * (lam D b * derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) ^ 2 / 56) ^ 4 =
    b 0 / b 1 / s ^ 8 * (lam D b * (s * derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) ^ 2 / 56) ^ 4 by field_simp, map_mul, map_pow,
    map_div₀ v (_ * _), map_mul, map_pow, f1, l1, group_span_via_action, v_at_56_eq_one]
  simp

end bounded_height_framework.valuation_geometric_conditions.derivation_valuation_bounds
