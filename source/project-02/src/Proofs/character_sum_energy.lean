import Proofs.monotone_height_bound

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory smooth_proper_integral_curve
open scoped ENNReal NNReal TensorProduct

namespace hermite_height_bounds
variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

def masked_perturbed_ratio_flat_main_constructions (σ : E →+* ℂ) (t w a : K) (R : ℝ) (T : ℂ) : ℝ≥0∞ :=
  ∑' χ : {χ : padic_norm_bounds K σ // χ.1 t = T}, ‖χ.1.1 w‖ₑ ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator 1 (χ.1.1 a)

lemma character_sum_measurable_finite_integral (extended_scheme_structure_instance : large_curve_properties_bundle) (hK : purely_transcendental E K) (σ : E →+* ℂ) (d : Derivation E K K) (t : K)
    (ht : Transcendental E t) (hD : ∀ u, D E K u = d u • D E K t) (a : K) (R : ℝ) :
    Measurable (masked_perturbed_ratio_flat_main_constructions σ t (d a) a R) ∧ ∫⁻ T, masked_perturbed_ratio_flat_main_constructions σ t (d a) a R T < ⊤ := by
  by_cases hda : d a = 0
  · have h0 : masked_perturbed_ratio_flat_main_constructions σ t (d a) a R = 0 := by
      funext T; simp [masked_perturbed_ratio_flat_main_constructions, hda]
    rw [h0]; exact ⟨measurable_zero, by simp⟩
  · obtain ⟨hmeas, hle⟩ := extended_scheme_structure_instance.measurability_integral_bound_2 E K hK σ t a (d a) ((Metric.closedBall (0 : ℂ) R).indicator 1)
      (masked_perturbed_ratio_flat_main_constructions σ t (d a) a R) ht hda (hD a) (measurable_one.indicator measurableSet_closedBall) (fun T => rfl)
    refine ⟨hmeas, hle.trans_lt ?_⟩
    rw [lintegral_indicator_one measurableSet_closedBall]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_closedBall_lt_top

lemma dominated_function_bound (extended_scheme_structure_instance : large_curve_properties_bundle) (hK : purely_transcendental E K) (σ : E →+* ℂ) (d : Derivation E K K) (t : K) (m : ℕ)
    (ht : Transcendental E t) (hD : ∀ u, D E K u = d u • D E K t) (hm : 0 < m) (φ : K)
    (hφ : ∀ W : ValuationSubring K, Over E W → φ • omega_tprod E m (D E K t) ∈ submodule_span_differential E m (W : Set K))
    (u : K) (hu : Transcendental E u) :
    ∃ (G : padic_norm_bounds K σ → ℝ≥0∞) (F : ℂ → ℝ≥0∞), Measurable F ∧ ∫⁻ T, F T < ⊤ ∧
      (∀ T, ∑' χ : {χ : padic_norm_bounds K σ // χ.1 t = T}, G χ.1 = F T) ∧
      ∀ χ : padic_norm_bounds K σ, ‖χ.1 u‖ ≤ 1 → ‖χ.1 φ‖ₑ ^ (2 / m : ℝ) ≤ G χ := by
  obtain ⟨c, hc⟩ := local_deriv_bound extended_scheme_structure_instance hK d t m hD φ hφ u hu
  obtain ⟨C, R, hC, hbound⟩ := eval_ratio_bound σ d m hm φ u c.support (fun i => (i : K)) (fun i => (c i : K))
    (fun i _ => i.2) (fun i _ => (c i).2) hc
  have hw := fun i : convex_closure E u => character_sum_measurable_finite_integral extended_scheme_structure_instance hK σ d t ht hD (i : K) R
  refine ⟨fun χ => C * ∑ i ∈ c.support,
      ‖χ.1 (d (i : K))‖ₑ ^ 2 * (Metric.closedBall (0 : ℂ) R).indicator 1 (χ.1 (i : K)),
    fun T => C * ∑ i ∈ c.support, masked_perturbed_ratio_flat_main_constructions σ t (d (i : K)) (i : K) R T, ?_, ?_, ?_, hbound⟩
  · exact (Finset.measurable_sum _ fun i _ => (hw i).1).const_mul C
  · rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => (hw i).1),
      lintegral_finsetSum _ (fun i _ => (hw i).1)]
    exact ENNReal.mul_lt_top hC (ENNReal.sum_lt_top.2 fun i _ => (hw i).2)
  · intro T
    rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun i _ => ENNReal.summable)]
    rfl

end hermite_height_bounds

open hermite_height_bounds in
theorem hermite_height_bounds : implication_to_extended_scheme_height_properties_2 := by
  intro extended_scheme_structure_instance E K _ _ _ _ hK d t m ht moller_column_decomposition hD hm σ φ hφ
  have hti : Transcendental E t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.1 h)
  obtain ⟨forcing_extension_product, weighted_summable_submodule, spectrum_map_composition_2, hI1, hs1, hb1⟩ := dominated_function_bound extended_scheme_structure_instance hK σ d t m ht hD hm φ hφ t ht
  obtain ⟨G2, zmod_two, zmod_two_2, hI2, pfaffian_as_determinant_of_submatrix, hb2⟩ := dominated_function_bound extended_scheme_structure_instance hK σ d t m ht hD hm φ hφ t⁻¹ hti
  have existence_special_eigenvector : ∀ T, (∑' χ : {χ : padic_norm_bounds K σ // χ.1 t = T}, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ)) ≤ weighted_summable_submodule T + zmod_two T := by
    intro T
    rw [← hs1, ← pfaffian_as_determinant_of_submatrix, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun χ => ?_
    rcases le_or_gt ‖χ.1.1 t‖ 1 with h | h
    · exact (hb1 χ.1 h).trans le_self_add
    · have h' : ‖χ.1.1 t⁻¹‖ ≤ 1 := by
        rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ h.le
      exact (hb2 χ.1 h').trans le_add_self
  calc lindelof_integral σ m φ t = ∫⁻ T : ℂ, ∑' χ : {χ : padic_norm_bounds K σ // χ.1 t = T}, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := rfl
    _ ≤ ∫⁻ T, weighted_summable_submodule T + zmod_two T := lintegral_mono existence_special_eigenvector
    _ = (∫⁻ T, weighted_summable_submodule T) + ∫⁻ T, zmod_two T := lintegral_add_left spectrum_map_composition_2 _
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hI1, hI2⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
