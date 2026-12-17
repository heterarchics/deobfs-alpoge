import Proofs.algebraic_adjoin_transitivity_2

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation IntermediateField Module Set
open scoped NNReal

theorem transcendence_degree_bound_alias_valuation_implication_chain_2_3 : transcendence_degree_bound_alias_valuation_implication_chain_2_2 := by
  intro F M σ τ _ _ _ _ _ z y hz h
  have hi : (AlgebraicIndependent.matroid F M).Indep (range z) := hz.to_subtype_range
  have := (hi.encard_le_eRk_of_subset (X := (AlgebraicIndependent.matroid F M).closure (range y)) (by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact isAlgebraic_adjoin_iff.1 (h i))).trans ((Matroid.eRk_closure_eq _ _).trans_le (Matroid.eRk_le_encard _ _))
  rw [← image_univ, ← image_univ, hz.injective.encard_image] at this
  have := this.trans (encard_image_le _ _)
  rw [encard_univ, encard_univ, ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card] at this
  exact_mod_cast this

theorem degree_transfer_shifted_sequence : bounded_dependence_growth := by
  intro hE F M _ _ _
  refine ⟨fun ⟨S, hS⟩ => ?_, fun m x y hx hy => ⟨hy, ?_⟩⟩
  · have : Algebra.IsAlgebraic (Algebra.adjoin F (S : Set M)) M :=
      ⟨fun z => isAlgebraic_adjoin_iff.1 (is_algebraic_intermediate_field (hS ▸ mem_top))⟩
    obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := F) (S : Set M)
    have := (S.finite_toSet.subset ht).fintype
    refine ⟨_, Subtype.val ∘ (Fintype.equivFin t).symm, hb.1.comp _ (Equiv.injective _), ?_⟩
    rw [(Equiv.surjective _).range_comp]
    refine finite_dim_of_alg_indep_gen S.finite_toSet (eq_top_iff.2 fun z _ => (adjoin_adjoin_eq_adjoin_union _ _ z).2 ?_)
      fun z _ => hb.isAlgebraic_field.1 z
    exact adjoin.mono F _ _ subset_union_right (hS ▸ mem_top)
  · obtain ⟨T, hT⟩ := hx.eval_term
    refine finite_dim_of_alg_indep_gen ((finite_range x).union T.finite_toSet)
      (eq_top_iff.2 fun z _ => (adjoin_adjoin_eq_adjoin_union _ _ z).2 (adjoin.mono F _ _ subset_union_right (hT ▸ mem_top)))
      fun z _ => by_contra fun hz => ?_
    simpa using hE F M _ _ _ x (alg_indep_extend_by_transcendental hy hz) fun _ => hx.residue_field_morphism _

theorem implication_transcendence_to_algebraic_transfer : transcendence_bound_implies_algebraic_transfer := by
  intro hE F M E _ _ _ _ _ _ _ r x S z hx hz hm u u' hu
  by_contra hu'
  have h1 := alg_indep_extend_by_transcendental hz (u := algebraMap M E u) fun h => hu ((is_algebraic_adjoin_iterated_iff_union _ _ _).1 h)
  have h2 := alg_indep_extend_by_transcendental h1 (u := algebraMap M E u') fun h => hu' (by
    rwa [option_elim_range, is_algebraic_adjoin_iterated_iff_union, ← union_assoc, ← is_algebraic_adjoin_iterated_iff_union] at h)
  have hM : ∀ c, IsAlgebraic (adjoin (adjoin F S) (range (algebraMap M E ∘ x))) (algebraMap M E c) := fun c => by
    rw [is_algebraic_adjoin_iterated_iff_union, range_comp]
    exact algebraic_subset_monotone subset_union_right (alg_hom_preserves_algebraic (IsScalarTower.toAlgHom F M E) (hx.residue_field_morphism c))
  have := hE _ E _ _ _ (algebraMap M E ∘ x) h2 (by
    rintro (_ | _ | j)
    exacts [hM _, hM _, is_algebraic_adjoin_of_algebraic_elements hM (fun w hw => is_algebraic_intermediate_field
      ((adjoin_adjoin_eq_adjoin_union _ _ _).2 (subset_adjoin _ _ (.inl hw)))) (hm j)])
  simp at this

theorem implication_setup_to_determinant : implication_prop_f_g_to_i := by
  intro F M E _ _ _ _ _ _ _ σ τ x W hx hW
  have hs := algIndep_outside_adjoin (hx.free.sumElim_comp hW.free) (range .inl) .inr Sum.inr_injective (by simp)
  rw [← range_comp] at hs
  refine ⟨hs, ?_⟩
  obtain ⟨T, hT⟩ := hx.eval_term
  let f := IsScalarTower.toAlgHom F M E
  have hr : (range fun i => algebraMap M E (x i)) = f '' range x := range_comp f x
  rw [finite_dim_adjoin_iterated_iff_union, hr]
  refine finite_dim_of_alg_indep_gen (T.finite_toSet.image f) (eq_top_iff.2 fun z _ => (adjoin_adjoin_eq_adjoin_union _ _ z).2 ?_) ?_
  · have hz : z ∈ adjoin M (range W) := hW.top ▸ mem_top
    refine (Subfield.closure_le (t := (adjoin F _).toSubfield)).2 ?_ hz
    rintro _ (⟨c, rfl⟩ | hc)
    · refine adjoin.mono F _ _ ?_ (adjoin_image_under_ring_hom f (z := c) (hT ▸ mem_top))
      rw [union_assoc, image_union]
      exact subset_union_right
    · exact subset_adjoin _ _ (.inl (.inl hc))
  · rintro _ ⟨c, -, rfl⟩
    exact algebraic_subset_monotone subset_union_right (alg_hom_preserves_algebraic f (hx.residue_field_morphism c))

theorem triple_implication_chain_valuation_implication_chain_2 : inter_independence_condition := by
  intro hB hR hF F M E _ _ _ _ _ _ _ m x W A hx hW hA
  have h := (hB _ E).2 m _ _ (hR F M E _ _ x W hx hW) (hF F M E m x W A hx hW hA)
  refine ⟨linear_independence_of_transcendental_pair (hW.free.restrictScalars (algebraMap F M).injective) h.free, ?_⟩
  rw [scaled_y0, Sum.elim_range, ← finite_dim_adjoin_iterated_iff_union]
  exact h.fin

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain
