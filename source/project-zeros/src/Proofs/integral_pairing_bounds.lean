module
public import Proofs.cone_set_integrability
public import Proofs.inverse_measure_finiteness
public import Proofs.sequence_construction_nnreal
public import Proofs.cone_line_nondegeneracy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.integral_pairing_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller

variable {p : ℕ} [Fact p.Prime]

theorem entropy_bound_by_log {f g : ℝ → ℝ≥0} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ μ ∈ open_interval_one_to_p p, (f μ : ℝ) * g μ ≤ B) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g) ≤ B * Real.log p := by
  haveI := additive_combinatorics_sieve.frobenius_energy_measure.is_finite_measure_frobenius_energy_measure (p := p)
  unfold inner_product_module_map_teichmuller
  calc ∫ μ, ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ) ∂inverse_measure_on_Ico p ≤ ∫ _μ, B ∂inverse_measure_on_Ico p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) (integrable_const B)
          (Filter.Eventually.of_forall fun μ => ?_)
        simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps]
        by_cases h : μ ∈ open_interval_one_to_p p
        · simpa [Set.indicator_of_mem h] using hB μ h
        · simp [Set.indicator_of_notMem h, hB0]
    _ = B * Real.log p := by rw [integral_const, smul_eq_mul, additive_combinatorics_sieve.frobenius_energy_measure.entropy_real_part, mul_comm]

theorem integral_product_invariance {f g f' g' : ℝ → ℝ≥0} (h : ∀ μ ∈ open_interval_one_to_p p, f μ * g μ = f' μ * g' μ) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g) = inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f') (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g') := by
  unfold inner_product_module_map_teichmuller
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps]
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · simp only [Set.indicator_of_mem hμ]; exact_mod_cast h μ hμ
  · simp [Set.indicator_of_notMem hμ]

theorem integral_pairing_additive_in_first {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hh : Measurable h) (h_bounded_poly : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f + g)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p h) = inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p h) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p h) := by
  unfold inner_product_module_map_teichmuller
  rw [← integral_add (additive_combinatorics_sieve.Cone.rep_mul_integrable (Cone.bounded_lift_in_cone hf hfb).1 (Cone.bounded_lift_in_cone hh h_bounded_poly).1)
    (additive_combinatorics_sieve.Cone.rep_mul_integrable (Cone.bounded_lift_in_cone hg hgb).1 (Cone.bounded_lift_in_cone hh h_bounded_poly).1)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps]
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · simp [Set.indicator_of_mem hμ]; ring
  · simp [Set.indicator_of_notMem hμ]

end additive_combinatorics_sieve.integral_pairing_properties
