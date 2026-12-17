import Proofs.height_data_and_rules

namespace multivariate_polynomial_homogeneous

private theorem eq_log_multivariate_polynomial_homogeneous {x : ℤ} (hx : x ≠ 0) : bounded_height_framework.negation_vector x = Real.log x := by
  have h : (1 : ℝ) ≤ |(x : ℝ)| := by exact_mod_cast Int.one_le_abs hx
  rw [bounded_height_framework.negation_vector, max_eq_right h, Real.log_abs]

theorem log_approximation_by_arithmetic_progression {d : ℤ} (E : ℕ) {X : ℝ} (hd : d ≠ 0) (hX : 0 ≤ X) :
    ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ bounded_height_framework.negation_vector (1 + a * d ^ E) ∧
      bounded_height_framework.negation_vector (1 + a * d ^ E) ≤ X + E * bounded_height_framework.negation_vector d + 2 ∧ bounded_height_framework.negation_vector a ≤ X + 1 := by
  have d_le_e : d ^ E ≠ 0 := pow_ne_zero E hd
  set n := ⌈Real.exp X⌉₊
  obtain ⟨a, ha, habs⟩ : ∃ a : ℤ, a * d ^ E = n * |d ^ E| ∧ |a| = n := by
    rcases abs_choice (d ^ E) with h | h
    · exact ⟨n, by rw [h], Nat.abs_cast n⟩
    · exact ⟨-n, by rw [h]; ring, by rw [abs_neg, Nat.abs_cast]⟩
  have nonvanishing_log_representation : E * bounded_height_framework.negation_vector d = Real.log ((|d ^ E| : ℤ) : ℝ) := by
    rw [eq_log_multivariate_polynomial_homogeneous hd, ← Real.log_pow, Int.cast_abs, Real.log_abs, Int.cast_pow]
  set m := |d ^ E|
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Int.one_le_abs d_le_e
  have hy : 1 ≤ Real.exp X := Real.one_le_exp hX
  have hn : Real.exp X ≤ n := Nat.le_ceil _
  have hn' : (n : ℝ) < Real.exp X + 1 := Nat.ceil_lt_add_one (by positivity)
  have boolean_component_weight : (0 : ℝ) < 1 + n * m := by positivity
  have hv' : (1 + n * m : ℤ) ≠ 0 := by exact_mod_cast boolean_component_weight.ne'
  refine ⟨a, by rw [ha]; positivity, ?_, ?_, ?_⟩
  · rw [ha, eq_log_multivariate_polynomial_homogeneous hv', Real.le_log_iff_exp_le (by exact_mod_cast boolean_component_weight)]
    push_cast
    nlinarith
  · rw [ha, nonvanishing_log_representation, eq_log_multivariate_polynomial_homogeneous hv', Real.log_le_iff_le_exp (by exact_mod_cast boolean_component_weight), Real.exp_add,
      Real.exp_add, Real.exp_log (by positivity)]
    push_cast
    have h2 : Real.exp X + 2 ≤ Real.exp X * Real.exp 2 := by
      nlinarith [Real.add_one_le_exp 2]
    nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ m)]
  · have ha0 : a ≠ 0 := by
      rw [← abs_ne_zero, habs]
      exact_mod_cast Nat.one_le_iff_ne_zero.mp (Nat.one_le_cast.mp (hy.trans hn))
    rw [eq_log_multivariate_polynomial_homogeneous ha0, ← Real.log_abs, ← Int.cast_abs, habs, Real.log_le_iff_le_exp (by positivity),
      Real.exp_add]
    push_cast
    nlinarith [Real.add_one_le_exp 1]

end multivariate_polynomial_homogeneous
