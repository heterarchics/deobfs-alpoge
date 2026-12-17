import Proofs.subalgebra_approx_discriminant

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {g k : ℕ} {C : step_function_structure_matrix_step_filtration_foundations ℂ g}

private def ring_elem_of_index (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

private theorem ring_elem_zero_for_excluded (hC : C.good_hypotheses) {j : ℕ} (hj : j ∈ C.cardinality_delta_norm_bounds) : ring_elem_of_index C j = 0 :=
  Subtype.ext (hC.zero j hj)

theorem exists_power_basis (cl : conjecture_bundle_reduced_basis_valuation) (hC : C.good_hypotheses) :
    ∃ e : Module.Basis {j : ℕ // j ∉ C.cardinality_delta_norm_bounds} ℂ C.ring, ∀ j, (e j).1 = C.f j := by
  have hli : LinearIndependent ℂ fun j : {j : ℕ // j ∉ C.cardinality_delta_norm_bounds} => ring_elem_of_index C j := by
    refine linearIndependent_iff'.2 fun s c h i hi => ?_
    have h' := congrArg (fun y : C.ring => y.1.coeff (-(i.1 : ℤ))) h
    simp only [AddSubmonoidClass.coe_finsetSum, subalgebra_smul_coe_hahn_series, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      ring_elem_of_index, ZeroMemClass.coe_zero, HahnSeries.coeff_zero] at h'
    rw [Finset.sum_eq_single_of_mem i hi] at h'
    · simpa [hC.valuation_subring_span_decomposition _ i.2 _ i.2] using h'
    · intro j _ hj
      rw [hC.valuation_subring_span_decomposition _ j.2 _ i.2, ite_eq_right fun e => hj (Subtype.ext e).symm, smul_zero]
  refine ⟨Module.Basis.mk hli fun y _ => ?_, fun j => by rw [Module.Basis.mk_apply]; rfl⟩
  obtain ⟨m, hm⟩ := valuation_exists_nat y.1
  have hy : y = ∑ j ∈ Finset.range (m + 1), y.1.coeff (-(j : ℤ)) • ring_elem_of_index C j := Subtype.ext (by
    simpa only [AddSubmonoidClass.coe_finsetSum, subalgebra_smul_coe_hahn_series, ring_elem_of_index] using (cl g ℂ C hC).2.1 y.1 y.2 m hm)
  rw [hy]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  by_cases hj : j ∈ C.cardinality_delta_norm_bounds
  · rw [ring_elem_zero_for_excluded hC hj]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

theorem span_plus_subalgebra_is_top (cl : conjecture_bundle_reduced_basis_valuation) (product_gaussian_measure : subalgebra_genus_properties) (hC : C.good_hypotheses)
    (e : Module.Basis {j : ℕ // j ∉ C.cardinality_delta_norm_bounds} ℂ C.ring) (he : ∀ j, (e j).1 = C.f j) (A' : Subalgebra ℂ C.ring) {δ : ℕ}
    (hδ : Module.rank ℂ (C.ring ⧸ Subalgebra.toSubmodule A') = δ) (hk : 0 < k) (h_k_delta_bound_2 : 2 * (g + δ) ≤ k) :
    Subalgebra.toSubmodule A' ⊔ Submodule.span ℂ (e '' ((Finset.range k).subtype (· ∉ C.cardinality_delta_norm_bounds))) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨y', hy', a, h⟩ := decomposition_with_remainder_in_ideal cl product_gaussian_measure hC A' hδ hk h_k_delta_bound_2 y
  have hy : y = y' + ∑ j, a j • ring_elem_of_index C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, subalgebra_smul_coe_hahn_series, ring_elem_of_index] using h)
  rw [hy]
  refine Submodule.add_mem_sup hy' (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
  by_cases hj : j.1 ∈ C.cardinality_delta_norm_bounds
  · rw [ring_elem_zero_for_excluded hC hj]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨⟨j, hj⟩, by simp, Subtype.ext (he _)⟩

theorem valuation_preserved_by_linear_combination (cl : conjecture_bundle_reduced_basis_valuation) (hC : C.good_hypotheses) (e : Module.Basis {j : ℕ // j ∉ C.cardinality_delta_norm_bounds} ℂ C.ring)
    (he : ∀ j, (e j).1 = C.f j) (hk : 2 * g ≤ k) (hk' : k ∉ C.cardinality_delta_norm_bounds)
    (a : ((Finset.range k).subtype (· ∉ C.cardinality_delta_norm_bounds)) → ℂ) :
    leading_term_at_k k (e ⟨k, hk'⟩ + ∑ i : ((Finset.range k).subtype (· ∉ C.cardinality_delta_norm_bounds)), a i • e i : C.ring).1 := by
  have hf : leading_term_at_k k (C.f k) := (((cl g ℂ C hC).2.2.2.1 k hk _).2 ⟨0, by simp [shift]⟩).2
  simp only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, subalgebra_smul_coe_hahn_series, he]
  refine hf.has_finite_support_add (pole_bound_property.growth_bound_finset_sum fun i _ => pole_bound_property.smul _ fun n hn => ?_)
  have hi : i.1.1 < k := Finset.mem_range.1 (Finset.mem_subtype.1 i.2)
  exact (cl g ℂ C hC).2.2.1 _ n (by omega) (by omega)

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
