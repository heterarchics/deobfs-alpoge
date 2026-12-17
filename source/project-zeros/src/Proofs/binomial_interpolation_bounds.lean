module

public import Proofs.sieve_weight_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.binomial_matrix_interpolation_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

theorem scalar_mult_preserves_condition_scalar_mult_equiv_constructions {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa only [Pi.smul_apply] using (hm m).const_smul t
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · funext μ
    simp [hz m hm']

theorem interpolation_preserves_property_binomial_matrix_interpolation_properties {n r : ℕ} {b c : ℕ → ℝ → ℝ≥0} (hb : decreasing_truncated_sequence_prop n b) (hc : decreasing_truncated_sequence_prop n c) (i : Fin (r + 1)) :
    decreasing_truncated_sequence_prop n (weight_function_linear r b c i) := by
  obtain ⟨main_result_assembled_ultrametric_germ_davenport, ⟨B, hB⟩, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hbz⟩ := hb
  obtain ⟨preservation, ⟨C, hC⟩, hcd, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * B + C, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * b m μ + c m μ
    exact (measurable_const.mul (main_result_assembled_ultrametric_germ_davenport m)).add (preservation m)
  · simp only [weight_function_linear]
    exact add_le_add (mul_le_mul_of_nonneg_left (hB m μ) (by positivity)) (hC m μ)
  · simp only [weight_function_linear]
    exact add_le_add (mul_le_mul_of_nonneg_left (homogeneous_poly_eval_bound_galois_valuation_analytic_structure m μ) (by positivity)) (hcd m μ)
  · funext μ
    simp [weight_function_linear, hbz m hm, hcz m hm]

theorem interpolation_nnreal_bound {r : ℕ} {a μ : ℝ} (ha : 0 < a) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 2 * a) (i : Fin (r + 1)) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * spectral_character_approximation.cone_evaluation_bounds.density_x r i).toNNReal ≤ (r : ℝ≥0) := by
  rw [Real.toNNReal_le_iff_le_coe]
  push_cast
  have height_of_finite_family_nonneg : 0 ≤ 2 * μ / (3 * a) := by positivity
  have height_eq_one_when_in_ring : 2 * μ / (3 * a) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hir : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  simp only [spectral_character_approximation.cone_evaluation_bounds.density_x]
  nlinarith [mul_nonneg height_of_finite_family_nonneg (sub_nonneg.2 hir), mul_nonneg (sub_nonneg.2 height_eq_one_when_in_ring) kernel_preservation_bounded_height_polynomials_and_eigenform_exi]

theorem interpolation_preserves_condition {n r : ℕ} {a : ℝ} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : decreasing_truncated_sequence_prop n b)
    (hc : decreasing_truncated_sequence_prop n c) (hbs : ∀ j μ, b j μ ≠ 0 → 0 ≤ μ ∧ μ ≤ 2 * a) (i : Fin (r + 1)) :
    decreasing_truncated_sequence_prop n (weight_function_adjusted r a b c i) := by
  obtain ⟨main_result_assembled_ultrametric_germ_davenport, ⟨B, hB⟩, homogeneous_poly_eval_bound_galois_valuation_analytic_structure, hbz⟩ := hb
  obtain ⟨preservation, ⟨C, hC⟩, hcd, hcz⟩ := hc
  have co_intertwining : ∀ j μ, ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * spectral_character_approximation.cone_evaluation_bounds.density_x r i).toNNReal * b j μ ≤
      (r : ℝ≥0) * B := by
    intro j μ
    by_cases h0 : b j μ = 0
    · simp [h0]
    obtain ⟨hμ0, hμ1⟩ := hbs j μ h0
    exact mul_le_mul' (interpolation_nnreal_bound ha hμ0 hμ1 i) (hB j μ)
  refine ⟨fun m => ?_, ⟨C + (r : ℝ≥0) * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ => c m μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * spectral_character_approximation.cone_evaluation_bounds.density_x r i).toNNReal * b m μ
    exact (preservation m).add ((Measurable.real_toNNReal (by fun_prop)).mul (main_result_assembled_ultrametric_germ_davenport m))
  · simp only [weight_function_adjusted]
    exact add_le_add (hC m μ) (co_intertwining m μ)
  · simp only [weight_function_adjusted]
    exact add_le_add (hcd m μ) (mul_le_mul_of_nonneg_left (homogeneous_poly_eval_bound_galois_valuation_analytic_structure m μ) (by positivity))
  · funext μ
    simp [weight_function_adjusted, hbz m hm, hcz m hm]

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.binomial_matrix_interpolation_properties
