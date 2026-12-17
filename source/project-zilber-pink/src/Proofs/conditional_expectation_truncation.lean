module
public import Proofs.diophantine_approximation_majorant
public import Proofs.p_adic_grid_approximation
public import Proofs.lipschitz_fiber_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace additive_combinatorics_sieve.truncation_partition_and_conditional_expectation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem approx_le_density (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : upper_bound_function_additive_combinatorics_sieve k f μ ≤ f μ :=
  max_le tsub_le_self (half_le_self (f μ).2)

theorem measurable_op_k (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (upper_bound_function_additive_combinatorics_sieve k f) := by
  have hc : Continuous fun q : ℝ≥0 × ℝ => max (q.1 - Real.toNNReal q.2 / k) (q.1 / 2) := by fun_prop
  exact hc.measurable.comp (hf.prodMk measurable_id)

variable {p : ℕ} [Fact p.Prime]

theorem conditional_expectation_preserves_integrability (k : ℕ) {f : ℝ → ℝ≥0} (hf : measurable_bdd_above_on_Ico p f) : measurable_bdd_above_on_Ico p (upper_bound_function_additive_combinatorics_sieve k f) := by
  refine ⟨measurable_op_k k hf.1, ?_⟩
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨C, by rintro _ ⟨μ, hμ, rfl⟩; exact (approx_le_density k f μ).trans (hC ⟨μ, hμ, rfl⟩)⟩

theorem residual_preserves_integrability (k : ℕ) {f : ℝ → ℝ≥0} (hf : measurable_bdd_above_on_Ico p f) : measurable_bdd_above_on_Ico p (f - upper_bound_function_additive_combinatorics_sieve k f) :=
  hf.sub_2 (measurable_op_k k hf.1)

theorem conditional_expectation_pointwise_identity (k : ℕ) (f : ℝ → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) :
    (k : ℝ) ^ 2 * (((f μ : ℝ) - upper_bound_function_additive_combinatorics_sieve k f μ) * (2 * (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) - f μ)) =
      k * (μ * (2 * (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) - f μ)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have key : 2 * (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) - f μ = 0 ∨ (f μ : ℝ) - upper_bound_function_additive_combinatorics_sieve k f μ = μ / k := by
    unfold upper_bound_function_additive_combinatorics_sieve
    rcases le_total (f μ - Real.toNNReal μ / k) (f μ / 2) with h | h
    · left
      rw [max_eq_right h]
      push_cast
      ring
    · rw [max_eq_left h]
      by_cases hle : Real.toNNReal μ / k ≤ f μ
      · right
        rw [NNReal.coe_sub hle]
        push_cast [Real.coe_toNNReal _ hμ.le]
        ring
      · left
        have h0 : f μ - Real.toNNReal μ / k = 0 := tsub_eq_zero_of_le (le_of_not_ge hle)
        rw [h0] at h ⊢
        have rational_in_zmultiples_implies_zero : f μ = 0 := by
          have : f μ / 2 = 0 := le_antisymm h (by positivity)
          simpa using this
        simp [rational_in_zmultiples_implies_zero]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rcases key with h | h
  · rw [h]
    ring
  · rw [h]
    field_simp

theorem integral_with_respect_to_measure_p (g : ℝ → ℝ) :
    ∫ μ, g μ ∂inverse_measure_on_Ico p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : inverse_measure_on_Ico p = (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (by exact measurable_real_toNNReal.comp measurable_inv)]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

theorem conditional_expectation_integral_identity (k : ℕ) {f : ℝ → ℝ≥0} (hf : measurable_bdd_above_on_Ico p f) :
    (k : ℝ) * ((k : ℝ) * ∫ μ, (f μ : ℝ) * upper_bound_function_additive_combinatorics_sieve k f μ ∂inverse_measure_on_Ico p) -
        (k : ℝ) ^ 2 * (∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p + ∫ μ, ((f - upper_bound_function_additive_combinatorics_sieve k f) μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p) =
      k * ∫ μ in Set.Ico (1 : ℝ) p, (2 * (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) - f μ) := by
  have he := conditional_expectation_preserves_integrability k hf
  have hr := residual_preserves_integrability k hf
  have h0 := entropy_decomposition_determinant.module_map_teichmuller.orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.p_adic_measure_complement_zero (p := p)
  have i_two_ge_one : Integrable (fun μ => (f μ : ℝ) * upper_bound_function_additive_combinatorics_sieve k f μ) (inverse_measure_on_Ico p) := lipschitz_homomorphism_fiber_function.product_gamma_integrable hf he h0
  have inv_gamma_mul_eq_one : Integrable (fun μ => (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) ^ 2) (inverse_measure_on_Ico p) := by
    simpa [sq] using lipschitz_homomorphism_fiber_function.product_gamma_integrable he he h0
  have iterate_three_eq_compose : Integrable (fun μ => ((f - upper_bound_function_additive_combinatorics_sieve k f) μ : ℝ) ^ 2) (inverse_measure_on_Ico p) := by
    simpa [sq] using lipschitz_homomorphism_fiber_function.product_gamma_integrable hr hr h0
  rw [← integral_add inv_gamma_mul_eq_one iterate_three_eq_compose, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  have delta_x_expansion_sum : Integrable (fun a => (k : ℝ) * ((k : ℝ) * ((f a : ℝ) * upper_bound_function_additive_combinatorics_sieve k f a))) (inverse_measure_on_Ico p) :=
    (i_two_ge_one.const_mul _).const_mul _
  have delta_eq_difference : Integrable (fun a => (k : ℝ) ^ 2 * ((upper_bound_function_additive_combinatorics_sieve k f a : ℝ) ^ 2 + ((f - upper_bound_function_additive_combinatorics_sieve k f) a : ℝ) ^ 2))
      (inverse_measure_on_Ico p) := (inv_gamma_mul_eq_one.add iterate_three_eq_compose).const_mul _
  rw [← integral_sub delta_x_expansion_sum delta_eq_difference, integral_with_respect_to_measure_p, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
  have hsub : ((f - upper_bound_function_additive_combinatorics_sieve k f) μ : ℝ) = f μ - upper_bound_function_additive_combinatorics_sieve k f μ := by
    rw [Pi.sub_apply, NNReal.coe_sub (approx_le_density k f μ)]
  simp only [hsub]
  have fiber_product_construction := conditional_expectation_pointwise_identity k f hμ0
  field_simp
  linear_combination fiber_product_construction

end additive_combinatorics_sieve.truncation_partition_and_conditional_expectation
