import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem lattice_reduction_implies_extended_scheme : prop_implies_lattice_reduction_valuation_main_results_3 := by
  intro cl k F _ _ _ _ X
  have hM := cl.valuation_log_index_multiplicative_height_valuation_decompositio
  have hA := cl.multiplicative_to_additive_valuation
  have hloc : ∀ (P : valuation_subring_data_reduced_basis_valuation k F) n f, f ∈ center_subring P n ↔ P.upper_tail_sup n f := by
    intro P n f
    refine ⟨fun hf => ?_, fun hf => Submodule.subset_span hf⟩
    induction hf using Submodule.span_induction with
    | mem f hf => exact hf
    | zero => exact P.zero_base_valuation_arithmetic_laurent_series n
    | add f g _ _ hf hg => exact hA k F P n f g hf hg
    | smul c f _ hf =>
      rw [Algebra.smul_def]
      simpa using P.field_valuation_mul hM (P.zero_algebraMap cl.trivial_on_base c) hf
  refine ⟨hloc, fun E => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · ext f
    rw [cl.valuation_ring_membership, Submodule.mem_iInf]
    exact forall_congr' fun P => (hloc P _ f).symm
  · intro E' f hf f' hf'
    rw [cl.valuation_ring_membership] at hf hf' ⊢
    intro P
    rw [Finsupp.add_apply, neg_add]
    exact P.field_valuation_mul hM (hf P) (hf' P)
  · intro f
    by_cases hf : f = 0
    · simp [hf, valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
    · refine ((cl.valuation_finite_support_3 k F f hf).union E.support.finite_toSet).subset ?_
      intro P hP
      simp only [Set.mem_setOf_eq] at hP
      by_contra kernel_nonzero
      simp only [Set.mem_union, Set.mem_setOf_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
        not_not] at kernel_nonzero
      obtain ⟨h1, h2⟩ := kernel_nonzero
      exact hP (Or.inr (by omega))
  · intro hg
    have rr := cl.linear_dim_growth k F X E
    have hpos : 0 < finrank k (bounded_element_submodule k E) := by omega
    have kernel_nonzero : bounded_element_submodule k E ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨f, hf, rational_in_zmultiples_implies_zero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kernel_nonzero
    exact ⟨f, hf, rational_in_zmultiples_implies_zero⟩
  · intro hg P
    have nb := cl.rank_decrease k F E P hg
    have : FiniteDimensional k (bounded_element_submodule k (E - Finsupp.single P 1)) := cl.h_finite_dim_7 k F _
    have hnot : ¬ bounded_element_submodule k E ≤ bounded_element_submodule k (E - Finsupp.single P 1) := fun hle => by
      have := Submodule.finrank_mono hle
      omega
    obtain ⟨f, hf, hf'⟩ := SetLike.not_le_iff_exists.1 hnot
    have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => hf' (h ▸ Submodule.zero_mem _)
    refine ⟨f, hf, rational_in_zmultiples_implies_zero, ?_⟩
    rw [cl.valuation_ring_membership] at hf hf'
    obtain ⟨Q, hQ⟩ := not_forall.1 hf'
    have hQP : Q = P := by
      by_contra kernel_nonzero
      apply hQ
      simpa [Finsupp.single_apply, Ne.symm kernel_nonzero] using hf Q
    subst hQP
    have h1 := (Q.iff_le_valuation rational_in_zmultiples_implies_zero).1 (hf Q)
    have h2 : ¬ (-((E - Finsupp.single Q 1 : divisor_data k F) Q) ≤ Q.to_fin_conversion f) := fun h => hQ (Or.inr h)
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
    omega
  · intro f hf rational_in_zmultiples_implies_zero T
    have gauss_valuation_on_polynomials := cl.valuation_sep k F f rational_in_zmultiples_implies_zero
    rw [cl.valuation_ring_membership] at hf
    have hnn : ∀ P, 0 ≤ (property_closed_under_division k f + E) P := fun P => by
      rw [Finsupp.add_apply, valuation_agrees_with cl.valuation_finite_support_3 rational_in_zmultiples_implies_zero]
      have := (P.iff_le_valuation rational_in_zmultiples_implies_zero).1 (hf P)
      omega
    have hsum : ∑ P ∈ T, (P.to_fin_conversion f + E P) = ∑ P ∈ T, (property_closed_under_division k f + E) P := Finset.sum_congr rfl fun P _ => by
      rw [Finsupp.add_apply, valuation_agrees_with cl.valuation_finite_support_3 rational_in_zmultiples_implies_zero]
    have total_coeff_degree : E.degree_2 = (property_closed_under_division k f + E).degree_2 := by rw [add_is_additive, gauss_valuation_on_polynomials, zero_add]
    rw [hsum, total_coeff_degree]
    calc ∑ P ∈ T, (property_closed_under_division k f + E) P = ∑ P ∈ T.filter (· ∈ (property_closed_under_division k f + E).support), (property_closed_under_division k f + E) P := by
          rw [Finset.sum_filter_of_ne]
          intro P _ h
          exact Finsupp.mem_support_iff.2 h
      _ ≤ ∑ P ∈ (property_closed_under_division k f + E).support, (property_closed_under_division k f + E) P :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => (Finset.mem_filter.1 hP).2) (fun P _ _ => hnn P)
      _ = (property_closed_under_division k f + E).degree_2 := rfl
  · intro hg P h
    have hb : X.R 1 (-E) = ⊥ := cl.neg_degree_trivial k F (1 • X.K + -E) (by
      rw [add_is_additive, degree_smul, one_mul, valuation_neg_reduced_basis_valuation, cl.rank_formula_3 k F X]
      omega)
    have h_matrix_identity_2 := (cl.dual_height_monotonicity_statement k F X E {P} fun _ => h).2 (by
      intro q hq
      rw [hb, Submodule.mem_bot] at hq
      subst hq
      simp [Frame.residue_map_abbrev, valuation_subring_data_reduced_basis_valuation.basis_enum, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero])
    obtain ⟨f, h1, h2⟩ := h_matrix_identity_2
    exact ⟨f, h1 P (Finset.mem_singleton_self P), fun P' hP' => h2 P' (by simpa using hP')⟩

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
