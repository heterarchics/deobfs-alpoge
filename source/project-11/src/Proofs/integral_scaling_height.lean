import Proofs.absolute_logarithm_bounds
import Proofs.product_formula_weil_height

noncomputable section

namespace multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer

open NumberField Module _root_.diophantine_approximation_height_bounds

theorem integral_scaling_with_height_bound {K : Type} [Field K] [NumberField K] (x : K) :
    ∃ n : ℕ, 0 < n ∧ (∃ y : 𝓞 K, (y : K) = n * x) ∧ Real.log n ≤ finrank ℚ K * ht x ∧
      ∀ w : InfinitePlace K, Real.log (max 1 (w x)) ≤ finrank ℚ K * ht x := by
  obtain ⟨a, b, hb, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  replace hx : (a : K) / b = x := hx
  subst hx
  have corollary_Q : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨B, hB⟩ : Ideal.span {a, b} ∣ Ideal.span {b} :=
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span (by simp)))
  have hnorm : Ideal.absNorm (Ideal.span {a, b}) * Ideal.absNorm B = (Algebra.norm ℤ b).natAbs := by
    rw [← map_mul, ← hB, Ideal.absNorm_span_singleton]
  have kernel_nonzero : Ideal.absNorm (Ideal.span {a, b}) * Ideal.absNorm B ≠ 0 := by
    rw [hnorm, Int.natAbs_ne_zero]; exact Algebra.norm_ne_zero_iff.mpr corollary_Q
  obtain ⟨hI0, hB0⟩ := mul_ne_zero_iff.mp kernel_nonzero
  have nonvanishing_log_representation : multivariate_polynomial_homogeneous.weil_height_bounds_2.log_abs_norm_weil_height_bounds b =
      Real.log (Ideal.absNorm (Ideal.span {a, b}) : ℝ) + Real.log (Ideal.absNorm B : ℝ) := by
    rw [multivariate_polynomial_homogeneous.weil_height_bounds_2.log_abs_norm_weil_height_bounds, ← Int.cast_abs, ← Nat.cast_natAbs, ← hnorm, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast hI0) (by exact_mod_cast hB0)]
  have h_approx_bound_7 := multivariate_polynomial_homogeneous.weil_height_bounds_2.product_formula_number_field_weil_height_bounds K a b corollary_Q
  have log_height_bound : ∀ w : InfinitePlace K, 0 ≤ (w.mult : ℝ) * Real.log (max 1 (w ((a : K) / b))) :=
    fun w => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hS := Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => log_height_bound w
  have valuation_bound_3 := Real.log_natCast_nonneg (Ideal.absNorm B)
  refine ⟨Ideal.absNorm B, Nat.pos_of_ne_zero hB0, ?_, ?_, fun w => ?_⟩
  ·
    have hmem : (Ideal.absNorm B : 𝓞 K) * a ∈ Ideal.span {b} := by
      rw [hB, mul_comm]
      exact Ideal.mul_mem_mul (Ideal.absNorm_mem B) (Ideal.subset_span (by simp))
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨y, ?_⟩
    have h_derivative_bound_2 : (b : K) ≠ 0 := by exact_mod_cast corollary_Q
    have e : (y : K) * b = Ideal.absNorm B * a := by exact_mod_cast congrArg ((↑) : 𝓞 K → K) hy
    rw [mul_div_assoc', eq_div_iff h_derivative_bound_2, e]
  · linarith
  · calc Real.log (max 1 (w ((a : K) / b)))
        ≤ (w.mult : ℝ) * Real.log (max 1 (w ((a : K) / b))) :=
          le_mul_of_one_le_left (Real.log_nonneg (le_max_left _ _)) InfinitePlace.one_le_mult
      _ ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (max 1 (v ((a : K) / b))) :=
          Finset.single_le_sum (fun v _ => log_height_bound v) (Finset.mem_univ w)
      _ ≤ _ := by linarith

end multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer
