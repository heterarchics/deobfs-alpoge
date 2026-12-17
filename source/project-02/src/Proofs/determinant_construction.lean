import Proofs.constrained_solution_lattice
import Proofs.valuation_scaling_properties

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula

open scoped Classical NNReal

theorem result_main_implication : implication_prop_f_g_to_i := by
  intro grothendieck_group K L Ω F _ _ _ _ _ _ t ht X b S M hP s G E hs hG
  have cl := grothendieck_group.def_X
  have hM := K.fill L Ω F t ht X b S M hP
  choose pt existence_special_eigenvector using hM.is_match_at
  have v1 : ∀ β ∈ S.count_in_N, M.v β.1 ((s β.1)⁻¹ • G β) = 1 := fun β hβ => by
    rw [hM.tocompatible_valuation_axioms.val_smul_valuation_order_reduction, (hG β hβ).2.1, map_inv₀, inv_mul_cancel₀ (by simpa using hs _)]
  have product_triple_construction : ∀ β ∈ S.count_in_N, G β ≠ 0 := fun β hβ h => by simpa [h] using v1 β hβ
  obtain ⟨D, hD⟩ : ∃ D : divisor_data Ω F, ∀ x, D x = if M.sp x ∈ S.count_in_N then x.to_fin_conversion (G (M.sp x)) else
      if x = pt (M.sp x) then E (M.sp x).1 (M.sp x).2 else 0 := by
    refine ⟨_, divisor_data.finite_support_sum_eval _ (((S.count_in_N.finite_toSet.biUnion fun β hβ => cl.valuation_finite_support_3 Ω F _ (product_triple_construction β hβ)).union
      ((Finset.univ.sigma fun i => (E i).support).finite_toSet.image pt)).subset fun x hx => ?_)⟩
    rw [Function.mem_support] at hx
    split_ifs at hx with c1 c2
    exacts [Or.inl (Set.mem_biUnion (Finset.mem_coe.2 c1) hx), Or.inr ⟨M.sp x, by simpa using hx, c2.symm⟩,
      (hx rfl).elim]
  have charpoly_transfer_corollary : ∀ β ∈ S.count_in_N, ∀ x, M.Over x β → D x = x.to_fin_conversion (G β) := fun β hβ x hx => by
    rcases hx with h | h <;> rw [hD, h]
    exacts [if_pos hβ, by rw [if_pos (S.action_membership_equiv.2 hβ), (hG β hβ).1]]
  have subst_preserves_property : ∀ β ∉ S.count_in_N, M.ef β D = E β.1 β.2 := fun β hβ => by
    have normalized_valuation_ratio_core_diophantine_approximation : ∀ x, M.Over x β → M.sp x = β := fun x h => h.elim id fun h => h.trans (S.not_mem_ramification_iff_fixed.1 hβ)
    have := M.over_sum_eq_components D β
    rw [if_neg hβ, add_zero, finsum_eq_single (fun x => ∑ᶠ _ : M.Over x β, D x) (pt β) fun x hx =>
      finsum_eq_if.trans (ite_eq_right_iff.2 fun h => by rw [hD, normalized_valuation_ratio_core_diophantine_approximation x h, if_neg hβ, if_neg hx]),
      finsum_eq_if, if_pos (existence_special_eigenvector β), hD, normalized_valuation_ratio_core_diophantine_approximation _ (existence_special_eigenvector β), if_neg hβ,
      if_pos rfl] at this
    exact this.symm
  refine ⟨D, ?_, charpoly_transfer_corollary, fun x h h' => by rw [hD, if_neg h, h', ite_self], fun a ha frame_derivative_formula => ?_⟩
  · have sub : S.count_in_N ⊆ S.count_in_N ∪ (D.support.image M.sp ∪ Finset.univ.sigma fun i => (E i).support) :=
      Finset.subset_union_left
    rw [M.total_degree_eq_sum_components D _ fun x hx => Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hx)), S.sum_support_eq_finset_sum E
      (S.count_in_N ∪ (D.support.image M.sp ∪ Finset.univ.sigma fun i => (E i).support)) fun i P h => by simp [h],
      ← Finset.sum_sdiff sub, ← Finset.sum_sdiff sub,
      Finset.sum_congr rfl fun β h => subst_preserves_property β (Finset.mem_sdiff.1 h).2, add_right_inj]
    have : ∑ β ∈ S.count_in_N, (M.ef β D + M.ef (S.H_dominates_image β) D) = ∑ β ∈ S.count_in_N, (E β.1 β.2 + E (S.H_dominates_image β).1 (S.H_dominates_image β).2) :=
      Finset.sum_congr rfl fun β hβ => by
        have hβ' := S.action_membership_equiv.2 hβ
        have e1 := M.over_sum_eq_components D β
        have e2 := hM.slope β (G β) _ _ (v1 β hβ) ((hG β hβ).1 ▸ v1 _ hβ')
        rw [if_pos hβ] at e1 e2
        rw [← e1, finsum_congr fun x => finsum_congr (charpoly_transfer_corollary β hβ x), e2, ← (hG β hβ).2.2, ← (hG _ hβ').2.2, reduction_problem_data.map_stab,
          reduction_problem_data.map_stab, (hG β hβ).1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, S.sum_reindex_eq fun β => M.ef β D,
      S.sum_reindex_eq fun β => E β.1 β.2] at this
    omega
  · rw [cl.valuation_ring_membership] at ha
    have red : ∀ β ∈ S.count_in_N, M.v β.1 (a * G β) ≤ 1 ∧
        M.red β.1 (a * G β) = M.red β.1 (s β.1 • a) * M.map_stab s G β := fun β hβ => by
      rw [show a * G β = (s β.1 • a) * ((s β.1)⁻¹ • G β) by rw [smul_mul_smul_comm, mul_inv_cancel₀ (hs _), one_smul]]
      exact ⟨hM.tocompatible_valuation_axioms.val_mul_le_one (frame_derivative_formula _) (v1 β hβ).le, hM.cast_zmod_mul _ _ _ (frame_derivative_formula _) (v1 β hβ).le⟩
    have mem : ∀ β ∈ S.count_in_N, a * G β ∈ M.computable_with_exp_bound β := fun β hβ =>
      ⟨fun x hx => by simpa using x.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (ha x) (Or.inr (charpoly_transfer_corollary β hβ x hx).le), (red β hβ).1,
        (hG β hβ).1 ▸ (red _ (S.action_membership_equiv.2 hβ)).1⟩
    refine ⟨fun i => (cl.valuation_ring_membership _ _ _ _).2 fun P => (eq_or_ne _ 0).imp_right fun h0 => ?_, fun β hβ => ?_⟩
    · by_cases hβ : (⟨i, P⟩ : S.dependent_pair_type) ∈ S.count_in_N
      · have index_three : M.map_stab s G ⟨i, P⟩ ≠ 0 := (hM.tocompatible_valuation_axioms.red_ne_zero_iff_val_eq_one (v1 _ hβ).le).1 (v1 _ hβ)
        have := (hM.value _ _ (mem _ hβ)).1
        rw [(red _ hβ).2, valuation_subring_data_reduced_basis_valuation.iff_le_valuation _ (mul_ne_zero h0 index_three), cl.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ h0 index_three, (hG _ hβ).2.2] at this
        exact neg_le_iff_add_nonneg.2 this
      · have u1 := (hM.tocompatible_valuation_axioms.red_ne_zero_iff_val_eq_one (frame_derivative_formula i)).2 h0
        have a0 : a ≠ 0 := fun h => by simp [h] at u1
        have e1 := hM.slope ⟨i, P⟩ a _ (s i) u1 (by rwa [S.not_mem_ramification_iff_fixed.1 hβ])
        have e2 := M.over_sum_eq_components (property_closed_under_division Ω a) ⟨i, P⟩
        simp only [if_neg hβ, add_zero, valuation_agrees_with cl.valuation_finite_support_3 a0] at e1 e2
        have eval_one_neg_three_sum_twelve : M.ef ⟨i, P⟩ (property_closed_under_division Ω a + D) = M.ef ⟨i, P⟩ (property_closed_under_division Ω a) + M.ef ⟨i, P⟩ D :=
          Finsupp.sum_add_index' (by simp) fun _ _ _ => by split_ifs <;> simp
        rw [neg_le_iff_add_nonneg, ← e1, e2, ← subst_preserves_property _ hβ, ← eval_one_neg_three_sum_twelve]
        refine Finset.sum_nonneg fun x _ => ?_
        have := (x.iff_le_valuation a0).1 (ha x)
        simp only [Finsupp.add_apply, valuation_agrees_with cl.valuation_finite_support_3 a0]
        split_ifs <;> omega
    · rw [one_mul, ← (red β hβ).2, ← (red _ (S.action_membership_equiv.2 hβ)).2, (hG β hβ).1]
      exact hM.red_residue_map_compat b.2.1 (mem β hβ)

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula
