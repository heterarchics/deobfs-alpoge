module
public import Proofs.transcendental_valuation_li

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}

variable {x : L}

theorem transcendental_element_fraction_decomposition (hx : Transcendental index_degree (R.reduce_element x)) {c : L} (hc : c ∈ k⟮x⟯)
    (hW : c ∈ R.W) : ∃ a b : R.base_valuation_subring[X], R.valuation_map_derivation_preserves_valuation_lt_one_group (aeval x b) = 1 ∧ c = aeval x a / aeval x b := by
  classical
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k _).mp hc
  by_cases hs : aeval x s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  obtain ⟨-, i, hi⟩ := valuation_aeval_coefficient_bounds (R := R) hx s
  have hsi : s.coeff i ≠ 0 := by
    intro h0
    apply hs
    rw [← Valuation.zero_iff R.valuation_map_derivation_preserves_valuation_lt_one_group, hi, h0, map_zero, map_zero]
  have hu : algebraMap k L (s.coeff i)⁻¹ ≠ 0 := by simpa using hsi
  have hs' : R.valuation_map_derivation_preserves_valuation_lt_one_group (aeval x (C (s.coeff i)⁻¹ * s)) = 1 := by
    rw [map_mul, aeval_C, map_mul, hi, ← map_mul, ← map_mul, inv_mul_cancel₀ hsi, map_one, map_one]
  have hq : aeval x r / aeval x s = aeval x (C (s.coeff i)⁻¹ * r) / aeval x (C (s.coeff i)⁻¹ * s) := by
    simp only [map_mul, aeval_C]
    rw [mul_div_mul_left _ _ hu]
  have hs0 : aeval x (C (s.coeff i)⁻¹ * s) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hs'
    exact zero_ne_one hs'
  have hr' : R.valuation_map_derivation_preserves_valuation_lt_one_group (aeval x (C (s.coeff i)⁻¹ * r)) ≤ 1 := by
    have : aeval x (C (s.coeff i)⁻¹ * r) = aeval x r / aeval x s * aeval x (C (s.coeff i)⁻¹ * s) := by
      rw [hq, div_mul_cancel₀ _ hs0]
    rw [this, map_mul, hs', mul_one]
    exact mem_ring_iff_val_le_one.mp hW
  have hcoeff : ∀ p : k[X], R.valuation_map_derivation_preserves_valuation_lt_one_group (aeval x p) ≤ 1 → ∀ j, p.coeff j ∈ R.base_valuation_subring := fun p hp j =>
    ValuationSubring.mem_comap.mpr
      (mem_ring_iff_val_le_one.mpr (((valuation_aeval_coefficient_bounds (R := R) hx p).1 j).trans hp))
  obtain ⟨a, ha, -⟩ := lift_polynomial_coefficients_derivation_preserves_valuation_lt_one_group (hcoeff _ hr')
  obtain ⟨b, hb, -⟩ := lift_polynomial_coefficients_derivation_preserves_valuation_lt_one_group (hcoeff _ hs'.le)
  refine ⟨a, b, ?_, ?_⟩
  · rw [← aeval_map_algebraMap k, hb, hs']
  · rw [hq, ← ha, ← hb, aeval_map_algebraMap, aeval_map_algebraMap]

theorem valuation_ring_membership_in_transcendental_adjoin (hx : Transcendental index_degree (R.reduce_element x)) {c : L} (hc : c ∈ k⟮x⟯) :
    R.reduce_element c ∈ index_degree⟮R.reduce_element x⟯ := by
  by_cases hW : c ∈ R.W
  · obtain ⟨a, b, hb, rfl⟩ := transcendental_element_fraction_decomposition hx hc hW
    have hxW : x ∈ R.W := mem_ring_iff_val_le_one.mpr (transcendental_element_maps_to_one hx).le
    rw [(valuation_of_quotient_derivation_preserves_valuation_lt_one_group (aeval_mem_W_and_valuation hxW a).1 hb).2, (aeval_mem_W_and_valuation hxW a).2, (aeval_mem_W_and_valuation hxW b).2]
    have hmem : ∀ p : index_degree[X], aeval (R.reduce_element x) p ∈ index_degree⟮R.reduce_element x⟯ := fun p =>
      algebra_adjoin_le_adjoin index_degree _ (aeval_mem_adjoin_singleton index_degree _)
    exact div_mem (hmem _) (hmem _)
  · rw [coeff_of_not_mem_support hW]
    exact zero_mem _

variable {ι : Type} [Fintype ι] {y : ι → L}

theorem base_change_fiber_data.valuation_of_linear_combination_lower_bound (h : R.base_change_fiber_data x y) (c : ι → k⟮x⟯) (j : ι) :
    R.valuation_map_derivation_preserves_valuation_lt_one_group (c j : L) ≤ R.valuation_map_derivation_preserves_valuation_lt_one_group (∑ j, c j • y j) := by
  refine valuation_triangle_equality_derivation_preserves_valuation_lt_one_group (M := k⟮x⟯) h.mem (fun s d hd i hi => ?_) Finset.univ c
    (Finset.mem_univ j)
  have hmem : ∀ i, R.reduce_element (d i : L) ∈ index_degree⟮R.reduce_element x⟯ := fun i =>
    valuation_ring_membership_in_transcendental_adjoin h.transcendental_element.transcendental (d i).2
  have := linearIndependent_iff'.mp h.linearIndependent s (fun i => ⟨_, hmem i⟩) hd i hi
  exact congrArg Subtype.val this

theorem base_change_fiber_data.mem_span_iff_coefficients_in_ring (h : R.base_change_fiber_data x y) (c : ι → k⟮x⟯) :
    ∑ j, c j • y j ∈ R.W ↔ ∀ j, (c j : L) ∈ R.W := by
  constructor
  · intro hs j
    exact mem_ring_iff_val_le_one.mpr ((h.valuation_of_linear_combination_lower_bound c j).trans (mem_ring_iff_val_le_one.mp hs))
  · intro hc
    refine R.W.sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hc j) (h.mem j)

theorem base_change_fiber_data.kernel_span_coefficient_lift [transcendental_extension_class_valuation_derivation_degree k L] (h : R.base_change_fiber_data x y) {f : L} (hf : f ∈ R.W) :
    ∃ c : ι → k⟮x⟯, (∀ j, (c j : L) ∈ R.W) ∧ f = ∑ j, c j • y j := by
  have hmem : f ∈ Submodule.span k⟮x⟯ (Set.range y) := by
    rw [h.span_is_top_from_relation]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k⟮x⟯).mp hmem
  exact ⟨c, (h.mem_span_iff_coefficients_in_ring c).mp (hc ▸ hf), hc.symm⟩

theorem base_change_fiber_data.minpoly_coeff_in_ring [transcendental_extension_class_valuation_derivation_degree k L] (h : R.base_change_fiber_data x y) {f : L} (hf : f ∈ R.W) (i : ℕ) :
    ((minpoly k⟮x⟯ f).coeff i : L) ∈ R.W := by
  set O : ValuationSubring k⟮x⟯ := R.W.comap (algebraMap k⟮x⟯ L)
  let N : Submodule O L := Submodule.span O (Set.range y)
  have hN : ∀ g ∈ R.W, g ∈ N := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := h.kernel_span_coefficient_lift hg
    refine Submodule.sum_mem _ fun j _ => ?_
    have : c j • y j = (⟨c j, ValuationSubring.mem_comap.mpr (hc j)⟩ : O) • y j := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h_cross_ratio : ∀ g ∈ N, g ∈ R.W := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨j, rfl⟩ := hg
      exact h.mem j
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | smul a g _ hg =>
      rw [Algebra.smul_def]
      exact mul_mem (ValuationSubring.mem_comap.mp a.2) hg
  have hint : IsIntegral O f := by
    refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span (Set.finite_range y)) f fun g hg => ?_
    · intro hb
      have h1 := hN 1 R.W.one_mem
      rw [hb, Submodule.mem_bot] at h1
      exact one_ne_zero h1
    · exact hN _ (mul_mem hf (h_cross_ratio g hg))
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' k⟮x⟯ hint, coeff_map]
  exact ValuationSubring.mem_comap.mp ((minpoly O f).coeff i).2

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
