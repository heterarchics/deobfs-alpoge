module

public import Proofs.radical_abc_bound

@[expose] public section

namespace valuation_height_bounds_4

private theorem bernoulli_inequality_power {x δ : ℝ} (hδ : 0 ≤ δ) (hx : 1 + δ ≤ x) (e : ℕ) :
    1 + e * δ ≤ x ^ e :=
  (one_add_mul_le_pow (by linarith) e).trans (pow_le_pow_left₀ (by linarith) hx e)

private theorem inverse_delta_power_bound {x δ : ℝ} (hδ : 0 < δ) (hx : 1 + δ ≤ x) (e : ℕ) :
    (e + 1 : ℝ) ≤ (1 + δ⁻¹) * x ^ e := by
  have key : (1 + δ⁻¹) * (1 + e * δ) = 1 + e * δ + δ⁻¹ + e := by
    field_simp
    ring
  calc (e + 1 : ℝ) ≤ (1 + δ⁻¹) * (1 + e * δ) := by
        rw [key]
        have : 0 ≤ (e : ℝ) * δ := by positivity
        have : 0 ≤ δ⁻¹ := by positivity
        linarith
    _ ≤ (1 + δ⁻¹) * x ^ e :=
        mul_le_mul_of_nonneg_left (bernoulli_inequality_power hδ.le hx e) (by positivity)

theorem divisor_count_polynomial_bound_valuation_height_bounds_5_3 : divisor_count_polynomial_bound_valuation_height_bounds_5_2 := by
  intro h hh
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 <|
    ((tendsto_rpow_atTop hh).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 : ℝ)
  have hδ : (0 : ℝ) < 2 ^ h - 1 := sub_pos.2 (Real.one_lt_rpow (by norm_num) hh)
  set B : ℝ := 1 + (2 ^ h - 1)⁻¹
  have hB : 1 ≤ B := le_add_of_nonneg_right (inv_nonneg.2 hδ.le)
  refine ⟨B ^ N, fun n hn => ?_⟩
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by omega
  have hfac : ∀ p ∈ n.primeFactors, (n.factorization p + 1 : ℝ) ≤
      (if p < N then B else 1) * ((p : ℝ) ^ h) ^ n.factorization p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h_prime_contains
    · refine inverse_delta_power_bound hδ ?_ _
      rw [add_sub_cancel]
      exact Real.rpow_le_rpow (by norm_num) hp2 hh.le
    · have hp1 : 1 + 1 ≤ (p : ℝ) ^ h := by
        rw [one_add_one_eq_two]
        exact hN p (not_lt.1 h_prime_contains)
      have := bernoulli_inequality_power zero_le_one hp1 (n.factorization p)
      linarith
  have H_product_rule : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ h) ^ n.factorization p = (n : ℝ) ^ h := by
    rw [Finset.prod_congr rfl fun p _ => Real.rpow_pow_comm (Nat.cast_nonneg p) h _,
      Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    congr 1
    exact_mod_cast Nat.prod_factorization_pow_eq_self quadratic_form_real_part_nonnegativity
  have h_j_bound_5 : ∏ p ∈ n.primeFactors, (if p < N then B else 1) ≤ B ^ N := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    refine pow_le_pow_right₀ hB ((Finset.card_le_card fun p hp => ?_).trans
      (Finset.card_range N).le)
    exact Finset.mem_range.2 (Finset.mem_filter.1 hp).2
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, (n.factorization p + 1 : ℝ) := by
        rw [Nat.card_divisors quadratic_form_real_part_nonnegativity]
        push_cast
        rfl
    _ ≤ ∏ p ∈ n.primeFactors, ((if p < N then B else 1) * ((p : ℝ) ^ h) ^ n.factorization p) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) hfac
    _ = (∏ p ∈ n.primeFactors, (if p < N then B else 1)) * (n : ℝ) ^ h := by
        rw [Finset.prod_mul_distrib, H_product_rule]
    _ ≤ B ^ N * (n : ℝ) ^ h := by gcongr

end valuation_height_bounds_4
