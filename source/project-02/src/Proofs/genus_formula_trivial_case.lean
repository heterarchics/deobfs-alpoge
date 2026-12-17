import Proofs.valuation_axiom_hierarchy
import Proofs.shifted_valuation_divisor

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V IntermediateField Module

open Classical in
theorem trivial_implies_genus_formula (_h : prop_extends_trivial) : limit_closure_of_admissible := by
  intro K L _ _ _ _ _ _ x tr
  have := transcendental_finite_dimensional_valuation_derivation_degree tr
  have : CharZero K⟮x⟯ := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨d, moller_column_decomposition⟩ := existence_of_derivation_sending_transcendental_to_one (k := K) tr
  have hd : d ≠ 0 := fun e => by simp [e] at moller_column_decomposition
  obtain ⟨C, hC⟩ := existence_of_witness_for_nonzero_derivation hd
  have deg := (hC.defect_bound_expression hd).degree_2.1
  refine ⟨(C.support.filter fun P => P.1 x ≤ 1).image fun P => P.ev x, fun T A hA => ?_⟩
  have sc_from_ack_two := shifted_valuation_divisor.derivation_degree_sum_formula tr hd moller_column_decomposition hC T A hA
  have split : C.degree = ∑ P ∈ A, C P + ∑ P ∈ C.support \ A, C P := by
    rw [Finsupp.degree_apply, ← Finset.sum_inter_add_sum_sdiff C.support A]
    congr 1
    exact Finset.sum_subset Finset.inter_subset_right fun P hA hP =>
      Finsupp.notMem_support_iff.1 fun h => hP (Finset.mem_inter.2 ⟨h, hA⟩)
  have fin : ∀ P ∉ A, P.1 x ≤ 1 := fun P hP => not_lt.1 fun c => hP ((hA P).2 (.inl c))
  have nn : ∀ P ∈ C.support \ A, 0 ≤ C P := fun P hP => by
    rw [shifted_valuation_divisor.transcendental_valuation_identity hd moller_column_decomposition tr hC]
    have := shifted_valuation_divisor.positive_for_transcendental tr (fin P (Finset.mem_sdiff.1 hP).2)
    omega
  refine ⟨by linarith [Finset.sum_nonneg nn], fun h0 => ?_⟩
  have z : ∑ P ∈ C.support \ A, C P = 0 := Finset.sum_eq_zero fun P hP => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hP
    exact absurd ((hA P).2 (.inr (h0 (Finset.mem_image.2 ⟨P, Finset.mem_filter.2 ⟨h1, fin P h2⟩, rfl⟩)))) h2
  linarith

end bounded_height_framework.filter_structure_shift_lift_convexity
