module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

@[expose] public section

namespace spectral_character_approximation.bounded_variation_integral

theorem translation_bound_by_total_variation {T h : ℝ} (hh : 0 < h) (h_mem_t : h ≤ T) {F : ℝ → ℝ}
    (hm : Measurable F) (hbv : BoundedVariationOn F (Set.Icc 0 T)) :
    ∫ v in h..T, |F v - F (v - h)| ≤ h * (eVariationOn F (Set.Icc 0 T)).toReal := by
  set s := Set.Icc (0 : ℝ) T with hs
  have hT : 0 ≤ T := hh.le.trans h_mem_t
  have hl : LocallyBoundedVariationOn F s := hbv.locallyBoundedVariationOn
  have h0 : (0 : ℝ) ∈ s := ⟨le_rfl, hT⟩
  have h_total_degree : h ∈ s := ⟨hh.le, h_mem_t⟩
  have hTs : T ∈ s := ⟨hT, le_rfl⟩
  have height_product_bound : T - h ∈ s := ⟨by linarith, by linarith⟩
  set V : ℝ → ℝ := variationOnFromTo F s 0 with hV
  have v_monotone : MonotoneOn V s := variationOnFromTo.monotoneOn hl h0
  have h_is_integral_7 : ∀ a b, a ∈ s → b ∈ s → IntervalIntegrable V MeasureTheory.volume a b :=
    fun a b ha hb => (v_monotone.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have h_integrable_11 : IntervalIntegrable (fun v => V (v - h)) MeasureTheory.volume h T := by
    apply MonotoneOn.intervalIntegrable
    intro x hx y hy hxy
    rw [Set.uIcc_of_le h_mem_t] at hx hy
    exact v_monotone ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (by linarith)
  have existence_special_eigenvector : ∀ v ∈ Set.Icc h T, |F v - F (v - h)| ≤ V v - V (v - h) := fun v boolean_component_weight =>
    variationOnFromTo.abs_sub_le_sub_of_le hl h0 ⟨by linarith [boolean_component_weight.1], by linarith [boolean_component_weight.2]⟩
      ⟨by linarith [boolean_component_weight.1], boolean_component_weight.2⟩ (by linarith)
  have hD : IntervalIntegrable (fun v => V v - V (v - h)) MeasureTheory.volume h T :=
    (h_is_integral_7 h T h_total_degree hTs).sub h_integrable_11
  have integral_product_lift : IntervalIntegrable (fun v => |F v - F (v - h)|) MeasureTheory.volume h T := by
    refine hD.mono_fun (by fun_prop : Measurable fun v => |F v - F (v - h)|).aestronglyMeasurable ?_
    rw [Set.uIoc_of_le h_mem_t]
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun v boolean_component_weight => ?_)
    simp only [Real.norm_eq_abs, abs_abs]
    exact (existence_special_eigenvector v ⟨boolean_component_weight.1.le, boolean_component_weight.2⟩).trans (le_abs_self _)
  have hshift : ∫ v in h..T, V (v - h) = ∫ v in (0 : ℝ)..(T - h), V v := by
    have e := intervalIntegral.integral_comp_sub_right (f := V) (a := h) (b := T) h
    simpa only [sub_self] using e
  have e1 := intervalIntegral.integral_add_adjacent_intervals (h_is_integral_7 0 h h0 h_total_degree) (h_is_integral_7 h T h_total_degree hTs)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (h_is_integral_7 0 (T - h) h0 height_product_bound)
    (h_is_integral_7 (T - h) T height_product_bound hTs)
  have bound_monotone_exponent : ∫ v in (T - h)..T, V v ≤ h * V T := by
    have hc := intervalIntegral.integral_mono_on (by linarith) (h_is_integral_7 (T - h) T height_product_bound hTs)
      (intervalIntegrable_const (c := V T)) (fun x hx => v_monotone ⟨by linarith [hx.1], hx.2⟩ hTs hx.2)
    simpa using hc
  have ideal_restriction_norm_bound : 0 ≤ ∫ v in (0 : ℝ)..h, V v :=
    intervalIntegral.integral_nonneg hh.le (fun x hx => variationOnFromTo.nonneg_of_le F s hx.1)
  have mem_v : V T = (eVariationOn F s).toReal := by
    rw [hV, variationOnFromTo.eq_of_le F s hT, hs, Set.inter_self]
  have log_bound_8 := intervalIntegral.integral_mono_on h_mem_t integral_product_lift hD existence_special_eigenvector
  rw [intervalIntegral.integral_sub (h_is_integral_7 h T h_total_degree hTs) h_integrable_11, hshift] at log_bound_8
  rw [← mem_v]
  linarith

end spectral_character_approximation.bounded_variation_integral
