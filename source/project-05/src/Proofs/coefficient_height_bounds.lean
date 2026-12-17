module
public import Proofs.algebraic_height_bounds_4
public import Proofs.valuation_height_properties

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open Polynomial diophantine_approximation_height_bounds

variable {F : Type} [Field F] [NumberField F]

private theorem coeff_bound_mul_X_algebraic_height_bounds_2_3 {Q : F[X]} {B : ℝ} (hB : 0 ≤ B) (hQ : ∀ k, ht (Q.coeff k) ≤ B)
    (k : ℕ) : ht ((X * Q).coeff k) ≤ B := by
  cases k with
  | zero => simpa using hB
  | succ k => simpa [coeff_X_mul] using hQ k

private theorem coeff_bound_mul_linear {Q : F[X]} {a : F} {b B : ℝ} (hB : 0 ≤ B) (ha : ht a ≤ b)
    (hQ : ∀ k, ht (Q.coeff k) ≤ B) (k : ℕ) : ht (((X - C a) * Q).coeff k) ≤ 2 * B + b + 1 := by
  have nonvanishing_log_representation : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [sub_mul, coeff_sub, coeff_C_mul]
  have h₁ := ht_sub_le ((X * Q).coeff k) (a * Q.coeff k)
  have h₂ := height_mul_le_add_height_bound_algebraic_independence a (Q.coeff k)
  linarith [coeff_bound_mul_X_algebraic_height_bounds_2_3 hB hQ k, hQ k]

private theorem coeff_bound_product_linear_factors_algebraic_height_bounds_2 (b : ℝ) (hb : 0 ≤ b) (s : Multiset F) :
    (∀ r ∈ s, ht r ≤ b) →
      ∀ k, ht ((s.map fun r => X - C r).prod.coeff k) ≤ (2 ^ s.card - 1) * (b + 1) := by
  induction s using Multiset.induction_on with
  | empty =>
    intro _ k
    rcases eq_or_ne k 0 with rfl | hk <;> simp [coeff_one, *]
  | cons a s ih =>
    intro hs k
    have hQ := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    have house_pow_le_pow_house : (1 : ℝ) ≤ 2 ^ s.card := one_le_pow₀ (by norm_num)
    have hB : 0 ≤ (2 ^ s.card - 1) * (b + 1) := mul_nonneg (by linarith) (by linarith)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    refine (coeff_bound_mul_linear hB (hs a (Multiset.mem_cons_self a s)) hQ k).trans_eq ?_
    ring

theorem opaque_theorem_10 : height_bound_polynomial_product_coefficients := by
  intro F _ _ s b hb hs k
  refine (coeff_bound_product_linear_factors_algebraic_height_bounds_2 b hb s hs k).trans ?_
  gcongr
  linarith

end valuation_height_bounds_4.algebraic_height_bounds
