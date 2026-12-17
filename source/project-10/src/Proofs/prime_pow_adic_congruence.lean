module

public import Proofs.weierstrass_discriminant_arithmetic

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

private theorem prime_pow_six_factorization_div (n p : ℕ) :
    (p : ℤ) ^ (6 * n.factorization p) ∣ (n : ℤ) ^ 6 := by
  have h := pow_dvd_pow_of_dvd (Nat.ordProj_dvd n p) 6
  rw [← pow_mul, mul_comm] at h
  exact_mod_cast h

theorem p_adic_implies_modular_main_theorem : p_adic_implies_modular := by
  intro hloc f hf n A B A' B' hA hB
  have hfac : ∀ p ∈ n.factorization.support,
      local_sign p (n.factorization p) A B = local_sign p (n.factorization p) A' B' ∧
        (local_sign p (n.factorization p) A B ≠ 0 →
          local_weight_weierstrass_curve_modular_arithmetic f p (n.factorization p) A B = local_weight_weierstrass_curve_modular_arithmetic f p (n.factorization p) A' B') :=
    fun p hp ↦ hloc f hf p (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)) _
      A B A' B' (hA.of_dvd (prime_pow_six_factorization_div n p))
      (hB.of_dvd (prime_pow_six_factorization_div n p))
  refine ⟨Finsupp.prod_congr fun p hp ↦ (hfac p hp).1, fun hs ↦ ?_⟩
  unfold global_sign Finsupp.prod at hs
  exact Finsupp.prod_congr fun p hp ↦ (hfac p hp).2 (Finset.prod_ne_zero_iff.mp hs p hp)

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
