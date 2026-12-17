module
public import Mathlib
public import Proofs.sieve_truncated_sequence
import Proofs.p_adic_grid_approximation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.measurable_bounded_integrals
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

def measurable_bounded_measurable_bounded_integrals (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ C : ℝ, ∀ μ, |f μ| ≤ C

variable {f g : ℝ → ℝ}

theorem measurable_bounded_measurable_bounded_integrals.add (hf : measurable_bounded_measurable_bounded_integrals f) (hg : measurable_bounded_measurable_bounded_integrals g) : measurable_bounded_measurable_bounded_integrals (fun μ => f μ + g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  exact ⟨hf.add hg, C + D, fun μ => (abs_add_le _ _).trans (add_le_add (hC μ) (hD μ))⟩

theorem measurable_bounded_measurable_bounded_integrals.sub_2 (hf : measurable_bounded_measurable_bounded_integrals f) (hg : measurable_bounded_measurable_bounded_integrals g) : measurable_bounded_measurable_bounded_integrals (fun μ => f μ - g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.sub hg, C + D, fun μ => ?_⟩
  show |f μ - g μ| ≤ C + D
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add (hC μ) (by rw [abs_neg]; exact hD μ))

theorem measurable_bounded_measurable_bounded_integrals.mul (hf : measurable_bounded_measurable_bounded_integrals f) (hg : measurable_bounded_measurable_bounded_integrals g) : measurable_bounded_measurable_bounded_integrals (fun μ => f μ * g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.mul hg, C * D, fun μ => ?_⟩
  show |f μ * g μ| ≤ C * D
  rw [abs_mul]
  exact mul_le_mul (hC μ) (hD μ) (abs_nonneg _) ((abs_nonneg _).trans (hC μ))

theorem measurable_bounded_measurable_bounded_integrals.small_scalar_mul (hf : measurable_bounded_measurable_bounded_integrals f) (c : ℝ) : measurable_bounded_measurable_bounded_integrals (fun μ => c * f μ) :=
  measurable_bounded_measurable_bounded_integrals.mul ⟨measurable_const, |c|, fun _ => le_rfl⟩ hf

theorem measurable_bounded_measurable_bounded_integrals.height_sum_le_bounded_arithmetic_instances_3 {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, measurable_bounded_measurable_bounded_integrals (F i)) :
    measurable_bounded_measurable_bounded_integrals (fun μ => ∑ i ∈ s, F i μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨measurable_const, 0, fun μ => by simp⟩
  | insert a s ha ih =>
    have hs : measurable_bounded_measurable_bounded_integrals (fun μ => ∑ i ∈ s, F i μ) := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hF : measurable_bounded_measurable_bounded_integrals (F a) := h a (Finset.mem_insert_self a s)
    simpa [Finset.sum_insert ha] using hF.add hs

theorem measurable_bounded_measurable_bounded_integrals.smooth_function_integrable {p : ℕ} [Fact p.Prime] (hf : measurable_bounded_measurable_bounded_integrals f) : Integrable f (inverse_measure_on_Ico p) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun μ => by rw [Real.norm_eq_abs]; exact hC μ)

theorem bounded_function_is_measurable_bounded {p : ℕ} {γ : ℝ → ℝ≥0} (hm : Measurable γ) {B : ℝ≥0} (hB : ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval p, γ μ ≤ B) :
    measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p γ μ : ℝ)) := by
  refine ⟨(measurable_coe_nnreal_real.comp (hm.indicator measurableSet_Ioo)), B, fun μ => ?_⟩
  simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2]
  by_cases h : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.support_interval p
  · rw [Set.indicator_of_mem h, NNReal.abs_eq]; exact_mod_cast hB μ h
  · simp [h]

theorem nonneg_valuation_additive {p : ℕ} [Fact p.Prime] (hf : measurable_bounded_measurable_bounded_integrals f) (hg : measurable_bounded_measurable_bounded_integrals g) :
    (∫ μ, f μ ∂inverse_measure_on_Ico p) + ∫ μ, g μ ∂inverse_measure_on_Ico p = ∫ μ, f μ + g μ ∂inverse_measure_on_Ico p :=
  (integral_add hf.smooth_function_integrable hg.smooth_function_integrable).symm

theorem integral_sub_measurable_bounded {p : ℕ} [Fact p.Prime] (hf : measurable_bounded_measurable_bounded_integrals f) (hg : measurable_bounded_measurable_bounded_integrals g) :
    (∫ μ, f μ ∂inverse_measure_on_Ico p) - ∫ μ, g μ ∂inverse_measure_on_Ico p = ∫ μ, f μ - g μ ∂inverse_measure_on_Ico p :=
  (integral_sub hf.smooth_function_integrable hg.smooth_function_integrable).symm

theorem rep_mul_integrable (p : ℕ) [Fact p.Prime] (c : ℝ) (f : ℝ → ℝ) :
    c * ∫ μ, f μ ∂inverse_measure_on_Ico p = ∫ μ, c * f μ ∂inverse_measure_on_Ico p :=
  (integral_const_mul c f).symm

theorem integral_finset_sum_measurable_bounded_integrals {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, measurable_bounded_measurable_bounded_integrals (F i)) :
    ∑ i ∈ s, ∫ μ, F i μ ∂inverse_measure_on_Ico p = ∫ μ, ∑ i ∈ s, F i μ ∂inverse_measure_on_Ico p :=
  (integral_finset_sum s fun i hi => (h i hi).smooth_function_integrable).symm

end additive_combinatorics_sieve.measurable_bounded_integrals
