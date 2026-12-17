import Proofs.sieve_bilinear_axioms
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds

open scoped NNReal
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure

variable {A : masking_structure} {n : ℕ} {K : valuation_system_axioms A n}

theorem valuation_system_axioms.arithmetic_intersection_structure.counting_function_nonneg_bounded (hN : K.arithmetic_intersection_structure) (I : K.C) : 0 ≤ K.sqrt_2 I ∧ K.sqrt_2 I ≤ K.x := by
  unfold valuation_system_axioms.sqrt_2
  split_ifs
  exacts [⟨le_rfl, hN.root_in_subfield.2.2.2.2.2⟩, ⟨hN.root_in_subfield.2.2.2.2.2, le_rfl⟩]

theorem valuation_system_axioms.arithmetic_intersection_structure.counting_function_upper_bound_main_estimates_and_descent (hN : K.arithmetic_intersection_structure) (t : ℝ) (I : K.C) : K.lemma_nat_inequality t I ≤ K.J / (K.Q : ℝ) ^ 12 - K.sqrt_2 I := by
  unfold valuation_system_axioms.lemma_nat_inequality
  split_ifs
  · exact le_rfl
  · linarith [(hN.counting_function_nonneg_bounded I).2, hN.flat.2, hN.j_positive, div_pos hN.j_positive (hN.q_pow_pos 12)]

theorem valuation_system_axioms.arithmetic_intersection_structure.exponential_bound_implies_zero (hN : K.arithmetic_intersection_structure) {t c : ℝ} {I : K.C} {z : ℤ} (ht : t < 3 * K.x) (hc : c ≤ 100)
    (hz : |(z : ℝ)| ≤ c * (Real.exp t * Real.exp (K.lemma_nat_inequality t I))) : z = 0 := by
  have left_kernel_of_one_minus_eps : 100 ≤ K.J := by
    have h := hN.scaled_power_inequality_parameter_bounds_inequalities hN.j_positive.le (show 0 < 60 by norm_num)
    rw [pow_zero, div_one] at h
    linarith [hN.root_in_subfield.1, hN.root_in_subfield.2.1, hN.root_in_subfield.2.2.1]
  have h₁ : Real.exp t * Real.exp (K.lemma_nat_inequality t I) ≤ Real.exp (-K.J) := by
    rw [← Real.exp_add, valuation_system_axioms.lemma_nat_inequality, if_neg ht.not_ge]
    exact Real.exp_le_exp.2 (by linarith [hN.flat.2])
  have h₂ : 100 * Real.exp (-K.J) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp K.J]
  have h₃ := (hz.trans (mul_le_mul hc h₁ (by positivity) (by norm_num))).trans_lt h₂
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h₃)

theorem prime_power_log_bound {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0} (hN : K.arithmetic_intersection_structure)
    (hR : dependency_structure K dep τ) {R : main_structure_main_estimates_and_descent K dep τ} {q : Nat.Primes} {m : ℕ} (hg : good_function_structure_probabilistic_independence_bounds R q m) {l : ι}
    (h : top K τ l ≠ threshold_count K τ l) : (m * threshold_count K τ l : ℕ) * Real.log (q : ℕ) < 3 * K.x := by
  refine lt_of_le_of_lt ?_ (not_le.1 fun h' => h ((hR.top_mem l).2.2.2 h'))
  rw [Nat.cast_mul, mul_right_comm, mul_comm]
  exact mul_le_mul_of_nonneg_left (hg.hi.trans (by linarith [hN.root_in_subfield.1])) (Nat.cast_nonneg _)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
