module
public import Proofs.weierstrass_discriminant_arithmetic

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

private lemma function_abs_bounded_by_one (p e : ℕ) (A B : ℤ) : |local_sign p e A B| ≤ 1 := by
  unfold local_sign
  split_ifs <;> simp

private lemma function_positive_weierstrass_curve_modular_arithmetic (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : 0 < p) (e : ℕ) (A B : ℤ) :
    0 < local_weight_weierstrass_curve_modular_arithmetic f p e A B := by
  unfold local_weight_weierstrass_curve_modular_arithmetic
  split_ifs <;> positivity

private lemma function_bounded_by_pe (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : 1 ≤ p) (e : ℕ) (A B : ℤ) :
    local_weight_weierstrass_curve_modular_arithmetic f p e A B ≤ (p : ℝ) ^ e := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  unfold local_weight_weierstrass_curve_modular_arithmetic
  split_ifs
  · exact one_le_pow₀ hp'
  all_goals
    exact (div_le_self (by positivity) (one_le_pow₀ hp')).trans
      (pow_le_pow_right₀ hp' (Nat.sub_le _ _))

theorem main_result_coefficient_bounded_property : coefficient_bounded_property := by
  intro f n A B
  refine ⟨?_, fun hn => ⟨?_, ?_⟩⟩
  · rw [global_sign, Finsupp.prod, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun p _ => function_abs_bounded_by_one p _ A B
  · rw [global_weight, Finsupp.prod, Nat.support_factorization]
    exact Finset.prod_pos fun p hp =>
      function_positive_weierstrass_curve_modular_arithmetic f (Nat.prime_of_mem_primeFactors hp).pos _ A B
  · rw [global_weight, Finsupp.prod, Nat.support_factorization]
    calc ∏ p ∈ n.primeFactors, local_weight_weierstrass_curve_modular_arithmetic f p (n.factorization p) A B
        ≤ ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p :=
          Finset.prod_le_prod₀ (fun p hp => (function_positive_weierstrass_curve_modular_arithmetic f
            (Nat.prime_of_mem_primeFactors hp).pos _ A B).le) fun p hp =>
            function_bounded_by_pe f (Nat.prime_of_mem_primeFactors hp).one_lt.le _ A B
      _ = n := by
        have h := Nat.prod_factorization_pow_eq_self (Nat.one_le_iff_ne_zero.mp hn)
        rw [Finsupp.prod, Nat.support_factorization] at h
        exact_mod_cast h

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
