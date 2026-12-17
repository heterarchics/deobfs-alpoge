module
public import Proofs.cyclotomic_map_domain
public import Proofs.algebraic_independence_valuation_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

private theorem algebra_map_compat_smul (c : F) (x : K) :
    algebraMap K L (c • x) = algebraMap F k c • algebraMap K L x := by
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def,
    ← IsScalarTower.algebraMap_apply]

theorem linear_independent_reductions.mem_W_iff_coefficients {ι : Type} [Fintype ι] {u : ι → K}
    (hu : R.linear_independent_reductions fun i => algebraMap K L (u i)) (c : ι → F) :
    algebraMap K L (∑ i, c i • u i) ∈ R.W ↔ ∀ i, algebraMap F L (c i) ∈ R.W := by
  rw [map_sum]
  simp only [algebra_map_compat_smul (k := k)]
  rw [hu.mem_span_iff_coefficients_in_ring Finset.univ fun i => algebraMap F k (c i)]
  simp only [Finset.mem_univ, true_implies, ValuationSubring.mem_comap,
    ← IsScalarTower.algebraMap_apply]

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] [IsAlgClosed index_degree] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair]
  {sp : place_type_measure_minkowski_constructions k L → place_type_measure_minkowski_constructions index_degree sum_type_with_bool_pair} {D : derivation_structure_standard_etale_charts k L}

variable (F) in
theorem preserves_divisor_support.finitely_supported_expansion (homogeneous_submodule_as_span : R.preserves_divisor_support sp) (h : R.degree_preservation_with_transcendental)
    (hD : 2 * (genus_2 k L : ℤ) - 1 ≤ D.degree) {ι : Type} {u : ι → K} (hu : ∀ i, algebraMap K L (u i) ∈ bounded_element_submodule D)
    (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hs : bounded_element_submodule (D.mapDomain sp) ≤ Submodule.span index_degree (Set.range fun i => R.reduce_element (algebraMap K L (u i))))
    {f : K} (hf : algebraMap K L f ∈ bounded_element_submodule D) (h_orthogonal_5 : algebraMap K L f ∈ R.W) :
    ∃ c : ι →₀ F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = c.sum fun i a => a • u i := by
  classical
  obtain ⟨κ, a, ha, h_deformation, hli⟩ :=
    exists_linearIndependent' index_degree fun i => R.reduce_element (algebraMap K L (u i))
  have hon : R.linear_independent_reductions fun j => algebraMap K L (u (a j)) := ⟨fun j => hW (a j), hli⟩
  have h_s_le_bound : Submodule.span k (Set.range fun j => algebraMap K L (u (a j))) ≤ bounded_element_submodule D :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hu (a j))
  have : FiniteDimensional k (Submodule.span k (Set.range fun j => algebraMap K L (u (a j)))) :=
    Submodule.finiteDimensional_of_le h_s_le_bound
  have hres : R.span_of_reduced_submodule (Submodule.span k (Set.range fun j => algebraMap K L (u (a j)))) =
      bounded_element_submodule (D.mapDomain sp) := by
    rw [hon.span_reduction_via_valuation_map]
    refine le_antisymm (Submodule.span_le.mpr ?_) (hs.trans_eq h_deformation.symm)
    rintro _ ⟨j, rfl⟩
    exact homogeneous_submodule_as_span D _ (hu (a j))
  have hS : Submodule.span k (Set.range fun j => algebraMap K L (u (a j))) = bounded_element_submodule D := by
    refine Submodule.eq_of_le_of_finrank_eq h_s_le_bound ?_
    obtain ⟨t, ht⟩ := h.h_trans_reduction
    rw [← (ht.scalar_extension_preserves_finrank _).2, hres]
    exact h.content_map_domain_eq hD
  have in_tsch_eval : f ∈ Submodule.span F (Set.range fun j => u (a j)) :=
    span_over_k_implies_span_over_F (k := k) (L := L) (u := fun j => u (a j)) (hS ▸ hf)
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp in_tsch_eval
  have is_unit_preserved_under_ring_map : algebraMap K L f =
      ∑ j ∈ d.support, algebraMap F k (d j) • algebraMap K L (u (a j)) := by
    rw [← hd, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => algebra_map_compat_smul _ _
  have hint : ∀ j ∈ d.support, algebraMap F k (d j) ∈ R.base_valuation_subring :=
    (hon.mem_span_iff_coefficients_in_ring _ _).mp (is_unit_preserved_under_ring_map ▸ h_orthogonal_5)
  refine ⟨Finsupp.embDomain ⟨a, ha⟩ d, fun i => ?_, ?_⟩
  · by_cases h0 : Finsupp.embDomain ⟨a, ha⟩ d i = 0
    · rw [h0, map_zero]
      exact R.W.zero_mem
    rw [← Ne, ← Finsupp.mem_support_iff, Finsupp.support_embDomain, Finset.mem_map] at h0
    obtain ⟨j, hj, rfl⟩ := h0
    have := hint j hj
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at this
    rwa [Finsupp.embDomain_apply_self]
  · rw [Finsupp.sum_embDomain]
    exact hd.symm

variable (F) in
theorem preserves_divisor_support.finite_indexed_expansion (homogeneous_submodule_as_span : R.preserves_divisor_support sp) (h : R.degree_preservation_with_transcendental)
    (hD : 2 * (genus_2 k L : ℤ) - 1 ≤ D.degree) {ι : Type} [Fintype ι] {u : ι → K}
    (hu : ∀ i, algebraMap K L (u i) ∈ bounded_element_submodule D) (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hs : bounded_element_submodule (D.mapDomain sp) ≤ Submodule.span index_degree (Set.range fun i => R.reduce_element (algebraMap K L (u i))))
    {f : K} (hf : algebraMap K L f ∈ bounded_element_submodule D) (h_orthogonal_5 : algebraMap K L f ∈ R.W) :
    ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • u i := by
  obtain ⟨c, hc, hfc⟩ := homogeneous_submodule_as_span.finitely_supported_expansion F h hD hu hW hs hf h_orthogonal_5
  exact ⟨c, hc, by rw [hfc, Finsupp.sum_fintype _ _ fun i => zero_smul F (u i)]⟩

theorem preserves_divisor_support.basis_existence_with_span_condition (homogeneous_submodule_as_span : R.preserves_divisor_support sp) (h : R.full_degree_preservation_over_subfield K)
    (hD : 2 * (genus_2 k L : ℤ) - 1 ≤ D.degree) {E : Submodule F K}
    (hE : Submodule.span k (algebraMap K L '' (E : Set K)) = bounded_element_submodule D) :
    ∃ e : Basis (Fin (finrank F E)) F E, (R.linear_independent_reductions fun a => algebraMap K L (e a)) ∧
      Submodule.span index_degree (Set.range fun a => R.reduce_element (algebraMap K L (e a))) = bounded_element_submodule (D.mapDomain sp) := by
  have hmem : ∀ x ∈ E, algebraMap K L x ∈ bounded_element_submodule D := fun x hx =>
    hE ▸ Submodule.subset_span ⟨x, hx, rfl⟩
  have : FiniteDimensional F E := by
    let b := Basis.ofVectorSpace F E
    have hli : LinearIndependent k fun i => algebraMap K L ((b i : E) : K) :=
      linear_independent_preserved_under_algebraMap k L
        (b.linearIndependent.map' E.subtype (Submodule.ker_subtype E))
    have h_ring_extension : LinearIndependent k fun i => (⟨_, hmem _ (b i).2⟩ : bounded_element_submodule D) :=
      LinearIndependent.of_comp (bounded_element_submodule D).subtype hli
    have := h_ring_extension.finite_of_isNoetherian
    exact Module.Finite.of_basis b
  obtain ⟨e, he⟩ := h.algebraic_independence_basis_existence E
  have h_deformation : Submodule.span k (Set.range fun a => algebraMap K L (e a : K)) = bounded_element_submodule D := by
    rw [← hE]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, (e a).2, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : x = ∑ a, e.repr ⟨x, hx⟩ a • (e a : K) := by
        have hsum := congrArg Subtype.val (e.sum_repr ⟨x, hx⟩)
        rw [Submodule.coe_sum] at hsum
        simp only [Submodule.coe_smul] at hsum
        exact hsum.symm
      rw [hx', map_sum]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [algebra_map_compat_smul (k := k)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  refine ⟨e, he, ?_⟩
  rw [← he.span_reduction_via_valuation_map, h_deformation, homogeneous_submodule_as_span.annihilator_map_domain_eq h.field_condition_implies hD]

theorem preserves_divisor_support.span_image_generates_mapped_module (homogeneous_submodule_as_span : R.preserves_divisor_support sp) (h : R.full_degree_preservation_over_subfield K)
    (hD : 2 * (genus_2 k L : ℤ) - 1 ≤ D.degree) {E : Submodule F K}
    (hE : Submodule.span k (algebraMap K L '' (E : Set K)) = bounded_element_submodule D) {ι : Type} [Fintype ι] {u : ι → K}
    (hu : ∀ i, u i ∈ E) (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hgen : ∀ f ∈ E, algebraMap K L f ∈ R.W →
      ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • u i) :
    Submodule.span index_degree (Set.range fun i => R.reduce_element (algebraMap K L (u i))) = bounded_element_submodule (D.mapDomain sp) := by
  obtain ⟨e, he, h_deformation⟩ := homogeneous_submodule_as_span.basis_existence_with_span_condition h hD hE
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact homogeneous_submodule_as_span D _ (hE ▸ Submodule.subset_span ⟨u i, hu i, rfl⟩)
  rw [← h_deformation, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, hc, hce⟩ := hgen (e a) (e a).2 (he.mem a)
  have hm : ∀ i ∈ Finset.univ, algebraMap K L (c i • u i) ∈ R.W ∧
      R.reduce_element (algebraMap K L (c i • u i)) =
        R.reduce_base_element (algebraMap F k (c i)) • R.reduce_element (algebraMap K L (u i)) := by
    intro i _
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact valuation_mul_property (mem_ring_iff_val_le_one.mp (hc i)) (hW i)
  simp only [SetLike.mem_coe]
  rw [hce, map_sum, coeff_finset_sum_derivation_preserves_valuation_lt_one_group fun i hi => (hm i hi).1]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [(hm i hi).2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
