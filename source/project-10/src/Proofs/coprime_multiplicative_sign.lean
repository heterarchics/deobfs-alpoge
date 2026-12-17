module

public import Proofs.multiplicative_function_conjectures

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open Real

private theorem coprime_factorization_supports_disjoint {m n : ℕ} (h : m.Coprime n) :
    Disjoint m.factorization.support n.factorization.support := by
  simpa [Nat.support_factorization] using h.disjoint_primeFactors

private theorem multiplicative_coprime_weierstrass_curve_modular_arithmetic_2 {m n : ℕ} (h : m.Coprime n) (A B : ℤ) :
    global_sign (m * n) A B = global_sign m A B * global_sign n A B := by
  rw [global_sign, Nat.factorization_mul_of_coprime h,
    Finsupp.prod_add_index_of_disjoint (coprime_factorization_supports_disjoint h)]
  rfl

private theorem multiplicative_coprime_weierstrass_curve_modular_arithmetic_3 (f : ℕ → ℤ → ℤ → ℕ) {m n : ℕ} (h : m.Coprime n) (A B : ℤ) :
    global_weight f (m * n) A B = global_weight f m A B * global_weight f n A B := by
  rw [global_weight, Nat.factorization_mul_of_coprime h,
    Finsupp.prod_add_index_of_disjoint (coprime_factorization_supports_disjoint h)]
  rfl

private theorem bound_for_sixth_powers (hper : modular_congruence_property) {f : ℕ → ℤ → ℤ → ℕ}
    (hf : stable_mod_p_for_p_2_3 f) (n : ℕ) :
    periodic_mod_m (n ^ 6) fun A B =>
      (global_sign n A B : ℝ) * global_weight f n A B ^ ((5 : ℝ) / 6) := by
  intro A B A' B' hA hB
  dsimp only
  push_cast at hA hB
  obtain ⟨hs, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ := hper f hf n A B A' B' hA hB
  by_cases h0 : global_sign n A B = 0
  · simp [h0, ← hs]
  · rw [hs, eval2_homogeneous_scaling_compatible_embedding_lifting h0]

theorem multiplicative_function_property_main : conjecture_multiplicative_sum_product_implication := by
  intro h_majorant_bound hper homogeneous_poly_eval_bound_galois_valuation_analytic_structure f hf
  refine ⟨by simp [counting_function_weierstrass_curve_modular_arithmetic, avg_function_over_range], by simp [counting_function_weierstrass_curve_modular_arithmetic, avg_function_over_range, global_sign,
    global_weight], fun m n hmn => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [(Nat.coprime_zero_left _).mp hmn, counting_function_weierstrass_curve_modular_arithmetic, avg_function_over_range]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [(Nat.coprime_zero_right _).mp hmn, counting_function_weierstrass_curve_modular_arithmetic, avg_function_over_range]
  calc counting_function_weierstrass_curve_modular_arithmetic f (m * n)
      = avg_function_over_range (m ^ 6 * n ^ 6) fun A B =>
          ((global_sign m A B : ℝ) * global_weight f m A B ^ ((5 : ℝ) / 6)) *
            ((global_sign n A B : ℝ) * global_weight f n A B ^ ((5 : ℝ) / 6)) := by
        rw [counting_function_weierstrass_curve_modular_arithmetic, mul_pow]
        congr 1
        funext A B
        rw [multiplicative_coprime_weierstrass_curve_modular_arithmetic_2 hmn, multiplicative_coprime_weierstrass_curve_modular_arithmetic_3 f hmn, Int.cast_mul,
          mul_rpow ((homogeneous_poly_eval_bound_galois_valuation_analytic_structure f m A B).2 hm).1.le ((homogeneous_poly_eval_bound_galois_valuation_analytic_structure f n A B).2 hn).1.le]
        ring
    _ = counting_function_weierstrass_curve_modular_arithmetic f m * counting_function_weierstrass_curve_modular_arithmetic f n :=
        h_majorant_bound _ _ _ _ (pow_pos hm 6) (pow_pos hn 6) (hmn.pow 6 6)
          (bound_for_sixth_powers hper hf m) (bound_for_sixth_powers hper hf n)

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
