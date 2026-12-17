module
public import Proofs.conditional_transcendence_2
public import Proofs.ramsey_height_bound
public import Proofs.finite_place_coprime
public import Proofs.coprime_zero_sum

@[expose] public section

namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

theorem product_prime_factors_ge_one (m : ℕ) : (1 : ℝ) ≤ ∏ p ∈ m.primeFactors, (p : ℝ) := by
  have h : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have h' : (1 : ℝ) ≤ ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast h
  rwa [Nat.cast_prod] at h'

theorem zero_sum_integer_component_bound {A : ℕ → ℕ → ℕ → ℕ} (hA : computable_bound_family A) (n : ℕ) (hn : 2 ≤ n)
    (x : Fin (n + 1) → ℤ) (hsum : ∑ i, x i = 0)
    (norm_sq_le_bound : ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0)
    (hg : Finset.univ.gcd x = 1) (i : Fin (n + 1)) :
    |(x i : ℝ)| ≤ Real.exp (A n 1 0) *
      (∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ)) ^ (n.choose 2 + 1) := by
  have h := ramsey_property_upper_bound hA integer_coprime_height_bound_instance degenerate_case_coprime_zero_sum_implies_unit
    n 0 hn x hsum hg norm_sq_le_bound i
  have hR : ((diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (∏ j, x j).natAbs : ℕ) : ℝ) =
      ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    rfl
  rw [hR] at h
  simp only [Nat.cast_zero, zero_add, div_one] at h
  rw [show ((n.choose 2 : ℕ) : ℝ) + 1 = ((n.choose 2 + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast] at h
  exact h

theorem power_bound_monotonicity {B C ρ : ℝ} {k : ℕ} (hB : B ≤ C) (hB0 : 0 ≤ B) (hρ : 1 ≤ ρ)
    (hk : k ≤ 4) : B * ρ ^ k ≤ C * ρ ^ 4 :=
  mul_le_mul hB (pow_le_pow_right₀ hρ hk) (by positivity) (hB0.trans hB)

theorem main_result_98 : triple_function_sum_bound := by
  intro A hA r x hr hsum norm_sq_le_bound hg i
  have hρ := product_prime_factors_ge_one (∏ j, x j).natAbs
  have implication_chain : Real.exp (A 2 1 0) ≤ Real.exp ((A 2 1 0 + A 3 1 0 : ℕ) : ℝ) :=
    Real.exp_le_exp.2 (by push_cast; linarith [(Nat.cast_nonneg (A 3 1 0) : (0 : ℝ) ≤ A 3 1 0)])
  have valuation_bound_3 : Real.exp (A 3 1 0) ≤ Real.exp ((A 2 1 0 + A 3 1 0 : ℕ) : ℝ) :=
    Real.exp_le_exp.2 (by push_cast; linarith [(Nat.cast_nonneg (A 2 1 0) : (0 : ℝ) ≤ A 2 1 0)])
  rcases hr with rfl | rfl
  · exact (zero_sum_integer_component_bound hA 2 le_rfl x hsum norm_sq_le_bound hg i).trans
      (power_bound_monotonicity implication_chain (Real.exp_pos _).le hρ (by decide))
  · exact (zero_sum_integer_component_bound hA 3 (by norm_num) x hsum norm_sq_le_bound hg i).trans
      (power_bound_monotonicity valuation_bound_3 (Real.exp_pos _).le hρ (by decide))

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
