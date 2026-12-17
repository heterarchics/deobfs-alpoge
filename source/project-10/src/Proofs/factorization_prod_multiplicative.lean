module

public import Proofs.bivariate_counting_estimate

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta

variable {R : Type*} [CommSemiring R]

private noncomputable def factorization_prod_arithmetic_function (g : ℕ → ℕ → R) : ArithmeticFunction R :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod g, by simp⟩

private lemma factorization_prod_eval_nonzero (g : ℕ → ℕ → R) {n : ℕ} (hn : n ≠ 0) :
    factorization_prod_arithmetic_function g n = n.factorization.prod g := by
  simp [factorization_prod_arithmetic_function, hn]

private lemma factorization_prod_is_multiplicative (g : ℕ → ℕ → R) :
    (factorization_prod_arithmetic_function g).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.2 ⟨by simp [factorization_prod_eval_nonzero], ?_⟩
  intro m n hm hn hmn
  rw [factorization_prod_eval_nonzero g (mul_ne_zero hm hn), factorization_prod_eval_nonzero g hm,
    factorization_prod_eval_nonzero g hn, Nat.factorization_mul_of_coprime hmn,
    Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors]

theorem divisor_sum_equals_euler_product : divisor_sum_euler_product := by
  intro R _ g hg M hM
  have hF := isMultiplicative_zeta.natCast.mul (factorization_prod_is_multiplicative g)
  have hsum : ∀ n ≠ 0, ∑ d ∈ n.divisors, d.factorization.prod g = (ζ * factorization_prod_arithmetic_function g) n :=
    fun n _ => by
      rw [coe_zeta_mul_apply]
      exact sum_congr rfl fun d hd => (factorization_prod_eval_nonzero g (Nat.ne_of_gt
        (Nat.pos_of_mem_divisors hd))).symm
  rw [hsum M hM, hF.multiplicative_factorization _ hM, Finsupp.prod, Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  rw [← hsum _ (pow_ne_zero _ hp'.ne_zero), Nat.sum_divisors_prime_pow hp']
  simp [hp'.factorization_pow, Finsupp.prod_single_index (hg p)]

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
