module
public import Proofs.multiplicative_function_conjectures

public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

private lemma avg_function_over_range_additive (m : ℕ) (φ ψ : ℤ → ℤ → ℝ) :
    avg_function_over_range m (fun A B => φ A B + ψ A B) = avg_function_over_range m φ + avg_function_over_range m ψ := by
  simp only [avg_function_over_range, Finset.sum_add_distrib, add_div]

private lemma sum_sub_x (m : ℕ) (φ ψ : ℤ → ℤ → ℝ) :
    avg_function_over_range m (fun A B => φ A B - ψ A B) = avg_function_over_range m φ - avg_function_over_range m ψ := by
  simp only [avg_function_over_range, Finset.sum_sub_distrib, sub_div]

private lemma sum_neg_weierstrass_curve_modular_arithmetic (m : ℕ) (φ : ℤ → ℤ → ℝ) :
    avg_function_over_range m (fun A B => -φ A B) = -avg_function_over_range m φ := by
  simp only [avg_function_over_range, Finset.sum_neg_distrib, neg_div]

private lemma sum_mul_scalar (m : ℕ) (φ : ℤ → ℤ → ℝ) (c : ℝ) :
    avg_function_over_range m (fun A B => φ A B * c) = avg_function_over_range m φ * c := by
  simp only [avg_function_over_range, ← Finset.sum_mul, div_mul_eq_mul_div]

private lemma sum_zero_weierstrass_curve_modular_arithmetic (m : ℕ) : avg_function_over_range m (fun _ _ => 0) = 0 := by
  simp [avg_function_over_range]

private lemma prime_power_reduction {p : ℕ} (hp : p.Prime) (e : ℕ) (A B : ℤ) :
    global_sign (p ^ e) A B = local_sign p e A B := by
  rw [global_sign, hp.factorization_pow, Finsupp.prod_single_index (by simp [local_sign])]

private lemma prime_power_reduction_parametric (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ)
    (A B : ℤ) : global_weight f (p ^ e) A B = local_weight_weierstrass_curve_modular_arithmetic f p e A B := by
  rw [global_weight, hp.factorization_pow, Finsupp.prod_single_index (by simp [local_weight_weierstrass_curve_modular_arithmetic])]

private lemma parametric_large_prime_formula (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (p_ge_five : 5 ≤ p) (k : ℕ) (A B : ℤ) :
    local_weight_weierstrass_curve_modular_arithmetic f p (k + 2) A B = (p : ℝ) ^ k := by
  simp [local_weight_weierstrass_curve_modular_arithmetic, show ¬ p < 5 by omega]

private lemma sum_of_special_function (height_product_bound_height_invariance_and_dependence : local_density_trivial_bound) (h_nonzero_points_sum : local_density_shifted_prime_ge5) {p : ℕ}
    (hp : p.Prime) (p_ge_five : 5 ≤ p) (k : ℕ) :
    avg_function_over_range (p ^ ((k + 2) * 6)) (fun A B => local_factor_contribution p A B k) =
      if k = 1 ∨ k = 2 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2)
      else if k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1)
      else 0 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases (show k ≤ 8 ∨ 9 ≤ k by omega) with hk | hk
  · interval_cases k <;>
      simp (disch := omega) [local_factor_contribution, sum_sub_x, sum_zero_weierstrass_curve_modular_arithmetic,
        height_product_bound_height_invariance_and_dependence p hp.one_lt.le, h_nonzero_points_sum p hp p_ge_five]
    all_goals field_simp
    all_goals ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 9 := ⟨k - 9, by omega⟩
    split_ifs with h₁ h₂
    · omega
    · omega
    · exact sum_zero_weierstrass_curve_modular_arithmetic _

private lemma sum_of_prime_power_function (hsplit : recurrence_relation_for_prime_ge5) (h_nodal_eq_map : local_density_prime_ge5)
    (height_product_bound_height_invariance_and_dependence : local_density_trivial_bound) (h_nonzero_points_sum : local_density_shifted_prime_ge5) {p : ℕ} (hp : p.Prime) (p_ge_five : 5 ≤ p) (k : ℕ) :
    avg_function_over_range (p ^ ((k + 2) * 6)) (fun A B => (local_sign p (k + 2) A B : ℝ)) =
      explicit_error_bound_term p k := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(hsplit p hp p_ge_five _ _).2.1, avg_function_over_range, explicit_error_bound_term]
  have bounded_dep_constant : (fun A B => (local_sign p (k + 2) A B : ℝ)) = fun A B =>
      indicator_prop (coprime_power_divides p (k + 1) A B) - indicator_prop (coprime_power_divides p (k + 2) A B) +
      ((if 5 ≤ k then
        indicator_prop (p_exact_divisibility_cond p (k - 4) A B) - indicator_prop (p_exact_divisibility_cond p (k - 3) A B)
      else 0) + local_factor_contribution p A B k) := by
    funext A B
    rw [(hsplit p hp p_ge_five A B).2.2 k hk, add_assoc]
  rw [bounded_dep_constant, avg_function_over_range_additive, sum_sub_x, avg_function_over_range_additive,
    sum_of_special_function height_product_bound_height_invariance_and_dependence h_nonzero_points_sum hp p_ge_five,
    h_nodal_eq_map p hp p_ge_five _ _ (by omega) (by omega), h_nodal_eq_map p hp p_ge_five _ _ (by omega) (by omega)]
  rcases lt_or_ge k 5 with h5 | h5
  · simp only [not_le.mpr h5, hk.ne', ↓reduceIte, sum_zero_weierstrass_curve_modular_arithmetic, explicit_error_bound_term]
    field_simp
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    rw [show j + 5 - 4 = j + 1 by omega, show j + 5 - 3 = j + 2 by omega]
    simp only [h5, hk.ne', ↓reduceIte, sum_sub_x, explicit_error_bound_term,
      h_nonzero_points_sum p hp p_ge_five (j + 1) ((j + 5 + 2) * 6) (by omega) (by omega),
      h_nonzero_points_sum p hp p_ge_five (j + 2) ((j + 5 + 2) * 6) (by omega) (by omega)]
    field_simp
    ring

theorem conjecture_holds : conjecture_prime_power_value_implication := by
  intro hsplit h_nodal_eq_map height_product_bound_height_invariance_and_dependence h_nonzero_points_sum f p hp p_ge_five
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨?_, fun k => ?_⟩
  · have hcoeff : counting_function_weierstrass_curve_modular_arithmetic f p = counting_function_weierstrass_curve_modular_arithmetic f (p ^ 1) := by rw [pow_one]
    have bounded_dep_constant : (fun A B => (local_sign p 1 A B : ℝ)) = fun A B =>
        -(indicator_prop (coprime_power_divides p 2 A B) + indicator_prop (p_pow_divisibility_weierstrass_curve_modular_arithmetic   p 1 2 A B)) :=
      funext₂ fun A B => (hsplit p hp p_ge_five A B).1
    rw [hcoeff, counting_function_weierstrass_curve_modular_arithmetic]
    simp only [prime_power_reduction hp, prime_power_reduction_parametric f hp]
    simp only [local_weight_weierstrass_curve_modular_arithmetic, Nat.one_lt_two, ↓reduceIte, Real.one_rpow, mul_one, ← pow_mul, bounded_dep_constant,
      sum_neg_weierstrass_curve_modular_arithmetic, avg_function_over_range_additive, h_nodal_eq_map p hp p_ge_five 2 (1 *      6) (by omega) (by omega),
      height_product_bound_height_invariance_and_dependence p hp.one_lt.le 1 2 (1 * 6) (by omega) (by omega)]
    field_simp
    ring
  · simp only [counting_function_weierstrass_curve_modular_arithmetic, prime_power_reduction hp, prime_power_reduction_parametric f hp,
      parametric_large_prime_formula f p_ge_five, sum_mul_scalar, ← pow_mul,
      sum_of_prime_power_function hsplit h_nodal_eq_map height_product_bound_height_invariance_and_dependence h_nonzero_points_sum hp p_ge_five]

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
