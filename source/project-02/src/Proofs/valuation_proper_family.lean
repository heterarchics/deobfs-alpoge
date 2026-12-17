module
public import Proofs.witte_vector_coefficients

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}

theorem valuation_triangle_equality_derivation_preserves_valuation_lt_one_group {M ι : Type} [Field M] [Algebra M L] {u : ι → L} (hu : ∀ i, u i ∈ R.W)
    (h : ∀ (s : Finset ι) (c : ι → M), ∑ i ∈ s, R.reduce_element (algebraMap M L (c i)) * R.reduce_element (u i) = 0 →
      ∀ i ∈ s, R.reduce_element (algebraMap M L (c i)) = 0)
    (s : Finset ι) (c : ι → M) {i : ι} (hi : i ∈ s) :
    R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap M L (c i)) ≤ R.valuation_map_derivation_preserves_valuation_lt_one_group (∑ j ∈ s, c j • u j) := by
  classical
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hmax⟩ := s.exists_max_image (fun j => R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap M L (c j))) ⟨i, hi⟩
  refine (hmax i hi).trans ?_
  by_cases h0 : c i0 = 0
  · simp [h0]
  have cons_le_sum_pairs : 0 < R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap M L (c i0)) := by
    rw [zero_lt_iff, Ne, Valuation.zero_iff, map_eq_zero]
    exact h0
  by_contra hlt
  rw [not_le] at hlt
  set a : ι → M := fun j => c j / c i0 with a_norm_sq
  have hva : ∀ j, R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap M L (a j)) =
      R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap M L (c j)) / R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap M L (c i0)) := by
    intro j
    simp only [a_norm_sq, map_div₀]
  have a_not_mem_w : ∀ j ∈ s, algebraMap M L (a j) ∈ R.W := by
    intro j hj
    rw [mem_ring_iff_val_le_one, hva j, div_le_one₀ cons_le_sum_pairs]
    exact hmax j hj
  have hS : ∑ j ∈ s, c j • u j = c i0 • ∑ j ∈ s, a j • u j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, a_norm_sq, mul_div_cancel₀ _ h0]
  have hlt' : R.valuation_map_derivation_preserves_valuation_lt_one_group (∑ j ∈ s, a j • u j) < 1 := by
    rw [hS, Algebra.smul_def, map_mul] at hlt
    have := hlt
    rw [← mul_one (R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap M L (c i0))), mul_assoc, one_mul] at this
    exact (mul_lt_mul_iff_right₀ cons_le_sum_pairs).mp this
  have hmem : ∀ j ∈ s, a j • u j ∈ R.W := fun j hj => by
    rw [Algebra.smul_def]
    exact mul_mem (a_not_mem_w j hj) (hu j)
  have sum_mem_2 : ∑ j ∈ s, a j • u j ∈ R.W := R.W.sum_mem hmem
  have hres : ∑ j ∈ s, R.reduce_element (algebraMap M L (a j)) * R.reduce_element (u j) = 0 := by
    rw [← (coeff_eq_zero_iff_val_lt_one sum_mem_2).mpr hlt', coeff_finset_sum_derivation_preserves_valuation_lt_one_group hmem]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Algebra.smul_def, coeff_mul_2 (a_not_mem_w j hj) (hu j)]
  have := h s a hres i0 kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  simp [a_norm_sq, div_self h0] at this

variable {ι : Type} {u : ι → L}

theorem linear_independent_reductions.valuation_of_unit_eq_one (hu : R.linear_independent_reductions u) (i : ι) : R.valuation_map_derivation_preserves_valuation_lt_one_group (u i) = 1 :=
  coeff_ne_zero_iff_val_eq_one.mp (hu.linearIndependent.ne_zero i)

theorem linear_independent_reductions.val_sum_geq_coeff_val (hu : R.linear_independent_reductions u) (s : Finset ι) (c : ι → k) {i : ι}
    (hi : i ∈ s) : R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap k L (c i)) ≤ R.valuation_map_derivation_preserves_valuation_lt_one_group (∑ j ∈ s, c j • u j) := by
  refine valuation_triangle_equality_derivation_preserves_valuation_lt_one_group hu.mem (fun t d hd j hj => ?_) s c hi
  simp only [valuation_compat_algebraMap, ← Algebra.smul_def] at hd ⊢
  rw [linearIndependent_iff'.mp hu.linearIndependent t (fun j => R.reduce_base_element (d j)) hd j hj, map_zero]

theorem linear_independent_reductions.mem_span_iff_coefficients_in_ring (hu : R.linear_independent_reductions u) (s : Finset ι) (c : ι → k) :
    ∑ j ∈ s, c j • u j ∈ R.W ↔ ∀ i ∈ s, c i ∈ R.base_valuation_subring := by
  constructor
  · intro h i hi
    rw [ValuationSubring.mem_comap, mem_ring_iff_val_le_one]
    exact (hu.val_sum_geq_coeff_val s c hi).trans (mem_ring_iff_val_le_one.mp h)
  · intro h
    exact R.W.sum_mem fun j hj => (smul_linear_char_p_frobenius_coefficients (h j hj) (hu.mem j)).1

theorem linear_independent_reductions.val_sum_eq_min_coeff_val (hu : R.linear_independent_reductions u) {s : Finset ι} (hs : s.Nonempty)
    (c : ι → k) : ∃ i ∈ s, R.valuation_map_derivation_preserves_valuation_lt_one_group (∑ j ∈ s, c j • u j) = R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap k L (c i)) := by
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hmax⟩ := s.exists_max_image (fun j => R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap k L (c j))) hs
  refine ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, le_antisymm ?_ (hu.val_sum_geq_coeff_val s c kernel_preservation_bounded_height_polynomials_and_eigenform_exi)⟩
  refine Valuation.map_sum_le _ fun j hj => ?_
  rw [Algebra.smul_def, map_mul, hu.valuation_of_unit_eq_one, mul_one]
  exact hmax j hj

theorem linear_independent_reductions.proper_family_linear_independent (hu : R.linear_independent_reductions u) : LinearIndependent k u := by
  refine linearIndependent_iff'.mpr fun s g hg i hi => ?_
  have := hu.val_sum_geq_coeff_val s g hi
  rw [hg, map_zero, le_zero_iff, Valuation.zero_iff] at this
  exact (FaithfulSMul.algebraMap_injective k L) (by rw [this, map_zero])

theorem linear_independent_reductions.comp {κ : Type} (hu : R.linear_independent_reductions u) {e : κ → ι} (he : Function.Injective e) :
    R.linear_independent_reductions (u ∘ e) :=
  ⟨fun i => hu.mem (e i), hu.linearIndependent.comp e he⟩

theorem linear_independent_reductions.span_reduction_via_valuation_map (hu : R.linear_independent_reductions u) :
    R.span_of_reduced_submodule (Submodule.span k (Set.range u)) =
      Submodule.span index_degree (Set.range fun i => R.reduce_element (u i)) := by
  classical
  apply le_antisymm
  · rw [radical_map_submodule_le_iff]
    intro f hf
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
    by_cases hW : (c.sum fun i a => a • u i) ∈ R.W
    · have hc := (hu.mem_span_iff_coefficients_in_ring c.support c).mp hW
      have hmem : ∀ j ∈ c.support, c j • u j ∈ R.W := fun j hj => (smul_linear_char_p_frobenius_coefficients (hc j hj) (hu.mem j)).1
      rw [Finsupp.sum, coeff_finset_sum_derivation_preserves_valuation_lt_one_group hmem]
      refine Submodule.sum_mem _ fun j hj => ?_
      rw [(smul_linear_char_p_frobenius_coefficients (hc j hj) (hu.mem j)).2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [coeff_of_not_mem_support hW]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact image_submodule_iff.mpr ⟨u i, Submodule.subset_span ⟨i, rfl⟩, hu.mem i, rfl⟩

theorem powers_of_transcendental_are_proper {x : L} (hx : Transcendental index_degree (R.reduce_element x)) :
    R.linear_independent_reductions fun i : ℕ => x ^ i := by
  have hxW : x ∈ R.W := mem_ring_iff_val_le_one.mpr (transcendental_element_maps_to_one hx).le
  refine ⟨fun i => pow_mem hxW i, ?_⟩
  simp only [coeff_pow_x]
  have hinj : LinearMap.ker (aeval (R := index_degree) (R.reduce_element x)).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx)
  have := (Polynomial.basisMonomials index_degree).linearIndependent.map' _ hinj
  convert this using 1
  ext i
  simp

theorem transcendental_over_base_field {x : L} (hx : Transcendental index_degree (R.reduce_element x)) : Transcendental k x := by
  have hli := (powers_of_transcendental_are_proper (R := R) hx).proper_family_linear_independent
  refine transcendental_iff.mpr fun p hp => ?_
  rw [aeval_eq_sum_range] at hp
  have h0 := linearIndependent_iff'.mp hli _ (fun i => p.coeff i) hp
  ext n
  rw [coeff_zero]
  by_cases hn : n ≤ p.natDegree
  · exact h0 n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  · exact coeff_eq_zero_of_natDegree_lt (not_le.mp hn)

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
