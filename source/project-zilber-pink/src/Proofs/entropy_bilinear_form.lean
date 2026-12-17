module
public import Proofs.p_adic_cone_construction
public import Proofs.sieve_truncated_sequence
public import Proofs.inverse_measure_finiteness
public import Proofs.spectrum_truncation_bounds
public import Proofs.truncated_integral_definitions

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.entropy_bilinear_form_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller

variable {p : ℕ} [Fact p.Prime]

private theorem interval_measurable : MeasurableSet (support_interval p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (property_of_base_function (p := p)).1.1

theorem entropy_bound_by_log {f g : ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ μ ∈ support_interval p, (f μ : ℝ) ≤ B)
    (hg : ∀ μ ∈ support_interval p, (g μ : ℝ) ≤ 1) : inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g) ≤ B * Real.log p := by
  have := additive_combinatorics_sieve.frobenius_energy_measure.is_finite_measure_frobenius_energy_measure (p := p)
  have hc : ∫ _μ, B ∂inverse_measure_on_Ico p = B * Real.log p := by
    simp only [integral_const, smul_eq_mul, additive_combinatorics_sieve.frobenius_energy_measure.entropy_real_part]
    ring
  unfold inner_product_module_map_teichmuller
  rw [← hc]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
    (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ support_interval p
  · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ]
    have h1 := hf μ hμ
    have h2 := hg μ hμ
    have h3 := NNReal.coe_nonneg (f μ)
    have h4 := NNReal.coe_nonneg (g μ)
    nlinarith
  · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ, hB]

theorem entropy_congruence {f g f' g' : ℝ → ℝ≥0} (h : ∀ μ ∈ support_interval p, (f μ : ℝ) * g μ = f' μ * g' μ) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g) = inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f') (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g') := by
  unfold inner_product_module_map_teichmuller
  congr 1
  funext μ
  by_cases hμ : μ ∈ support_interval p
  · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ]
    exact h μ hμ
  · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ]

private theorem entropy_integrability {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) :
    Integrable (fun μ => ((additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f μ : ℝ) * additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g μ)) (inverse_measure_on_Ico p) := by
  have := additive_combinatorics_sieve.frobenius_energy_measure.is_finite_measure_frobenius_energy_measure (p := p)
  obtain ⟨class_preserves_equivalence, hBf⟩ := hfb
  obtain ⟨dc_condition, hBg⟩ := hgb
  have hm : Measurable fun μ => ((additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f μ : ℝ) * additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g μ) :=
    ((hf.indicator interval_measurable).coe_nnreal_real).mul
      ((hg.indicator interval_measurable).coe_nnreal_real)
  refine Integrable.of_bound hm.aestronglyMeasurable ((class_preserves_equivalence : ℝ) * dc_condition) (Filter.Eventually.of_forall fun μ => ?_)
  have h1 : (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f μ : ℝ) ≤ class_preserves_equivalence := by
    by_cases hμ : μ ∈ support_interval p
    · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ]; exact_mod_cast hBf μ
    · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ]
  have h2 : (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g μ : ℝ) ≤ dc_condition := by
    by_cases hμ : μ ∈ support_interval p
    · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ]; exact_mod_cast hBg μ
    · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul h1 h2 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)

private theorem entropy_additivity_entropy_bilinear_form_identities {f f' g : ℝ → ℝ≥0} (hf : Measurable f) (hf' : Measurable f') (hg : Measurable g)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (f_prime_bounded : ∃ B : ℝ≥0, ∀ μ, f' μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (f + f')) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g) =
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f') (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g) := by
  unfold inner_product_module_map_teichmuller
  rw [← integral_add (entropy_integrability hf hg hfb hgb) (entropy_integrability hf' hg f_prime_bounded hgb)]
  congr 1
  funext μ
  by_cases hμ : μ ∈ support_interval p
  · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ, Pi.add_apply, NNReal.coe_add]
    ring
  · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ]

private theorem entropy_smul_entropy_bilinear_form_identities (c : ℝ≥0) (f g : ℝ → ℝ≥0) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c • f)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g) = c * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g) := by
  unfold inner_product_module_map_teichmuller
  rw [← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ support_interval p
  · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ]

end additive_combinatorics_sieve.entropy_bilinear_form_identities
