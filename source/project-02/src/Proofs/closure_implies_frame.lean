import Proofs.valuation_axiom_hierarchy
import Proofs.dual_basis_trace_valuation

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module valuation_basis_trace_duality

theorem closure_property_implies_frame (h : closure_property_axiom) : Frame := by
  intro K L _ _ _ _ _ _ W hW f hf
  classical
  have cl := h.closure K L W hW f hf
  haveI : Fintype (relevant_valuations_set W f) := cl.1.fintype
  haveI : FiniteDimensional K⟮f⟯ L := transcendental_finite_dimensional_valuation_derivation_degree hf
  obtain ⟨Λ⟩ := valuation_basis_data_nonempty h hW hf
  have hcard := index_card_equality h hW hf Λ
  let h_beta_3 := Basis.mk (algebraic_independent_cons h hW hf Λ) (span_G_is_top h hW hf Λ).ge
  let e := Fintype.equivFinOfCardEq hcard
  let β := h_beta_3.reindex e
  have hβ : ∀ a, β a = Λ.b (e.symm a) := fun a => by simp [β, h_beta_3]
  have beta_le_a : ∀ a, β a ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f := fun a => hβ a ▸ Λ.mem _
  have co_intertwining : ∀ x, (∀ V ∈ relevant_valuations_set W f, x ∈ V.V) → ∀ a, ∀ V ∈ relevant_valuations_set W f, (β.repr x a : L) ∈ V.V := by
    intro x hx a V hV
    rw [Basis.repr_reindex_apply]
    have ex : ∑ i, (h_beta_3.repr x i : L) * Λ.b i = x := by
      conv_rhs => rw [← h_beta_3.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply, Basis.mk_apply]
    exact pad_with_one h hW hf Λ (a := fun i => (h_beta_3.repr x i : L)) (fun i => (h_beta_3.repr x i).2)
      (fun V hV => by rw [ex]; exact hx V hV) _ V hV
  refine ⟨?_, valuation_bound_from_transcendental_valuation_basis_trace_duality h hW hf, ?_⟩
  · rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, ← hcard, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun V _ => by rw [Fintype.card_fin, Λ.rank]
  choose p hp hpW using fun a a' => cl.2.2.2.2.2.1 _ (mul_mem (beta_le_a a) (beta_le_a a'))
  let P : Matrix (Fin (finrank K⟮f⟯ L)) (Fin (finrank K⟮f⟯ L)) K[X] := Matrix.of p
  have det_bound_divisibility : aeval f P.det = ((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)).det : L) := by
    rw [AlgHom.map_det, ← IntermediateField.algebraMap_apply, RingHom.map_det]
    congr 1
    refine Matrix.ext fun a c => ?_
    simp only [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      IntermediateField.algebraMap_apply, P]
    exact (hp a c).symm
  obtain ⟨kernel_vanishes_on_range_complement, hV0⟩ := cl.2.1
  have u := gram_determinant_unit_valuation h hW hf β beta_le_a co_intertwining kernel_vanishes_on_range_complement hV0
  rw [← det_bound_divisibility] at u
  have hW' := (aeval_mem_iff_coeff_mem h hW hV0 _).1 ((kernel_vanishes_on_range_complement.V.valuation_le_one_iff _).1 u.le)
  obtain ⟨i, hi⟩ : ∃ i, ¬ W.valuation (P.det.coeff i) < 1 := by
    by_contra hc
    push_neg at hc
    exact ((aeval_valuation_lt_one_iff_coeff_lt_one h hW hf hV0 hW').2 hc).ne u
  have v1 : W.valuation (P.det.coeff i) = 1 :=
    le_antisymm ((W.valuation_le_one_iff _).2 (hW' i)) (not_lt.1 hi)
  have c0 : P.det.coeff i ≠ 0 := fun z => by rw [z, map_zero] at v1; exact zero_ne_one v1
  exact ⟨β, P, i, beta_le_a, fun a a' => hp a a', ⟨c0, (valuation_eq_one_iff_mem_and_inv_mem W c0).1 v1⟩, co_intertwining⟩

end bounded_height_framework.filter_structure_shift_lift_convexity
