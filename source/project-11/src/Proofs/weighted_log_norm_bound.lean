import Proofs.height_lattice_definitions
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

theorem weighted_log_norm_sum_inequality {N : ℕ} (T : Finset (FinitePlace K))
    (a : FinitePlace K → Fin N → ℕ) :
    ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      finite_place_log_sum_minus_one T a + Real.log (product_abs_norms_finite_places T) := by
  have kernel_nonzero : ∀ v : FinitePlace K, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≠ 0 := fun v => by
    have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.maximalIdeal.ne_bot
    exact_mod_cast this
  unfold finite_place_log_sum_minus_one product_abs_norms_finite_places
  rw [Real.log_prod (s := T) (f := fun v => (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
    (fun v _ => kernel_nonzero v), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have hl : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    apply Real.log_nonneg
    have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by exact_mod_cast kernel_nonzero v
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have e : ((∑ i, a v i : ℕ) : ℝ) ≤ (((∑ i, a v i) - 1 : ℕ) : ℝ) + 1 := by
    have : ∑ i, a v i ≤ (∑ i, a v i) - 1 + 1 := by omega
    exact_mod_cast this
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  calc ((∑ i, a v i : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
      ≤ ((((∑ i, a v i) - 1 : ℕ) : ℝ) + 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
        mul_le_mul_of_nonneg_right e hl
    _ = _ := by ring

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
