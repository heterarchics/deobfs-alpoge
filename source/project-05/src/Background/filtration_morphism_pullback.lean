import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.scheme_ideal_coprod
import Background.blowup_factorization
import Background.cosimplicial_transitions
import Background.ideal_sheaf_filtration_pullback
import Background.flat_morphism_reindex
import Background.scheme_stratum_pullback
import Background.simplicial_flat_morphism
import Background.koszul_transition_maps
import Background.flat_generalizing_map
import Background.ideal_sheaf_support_5
import Background.ideal_sheaf_morphism
import Background.single_step_resolution
import Background.nash_blowing_up_tower
import Background.transition_morphism_tower
import Background.affine_embedding_tower
import Background.scheme_iso_vanishing_ideal
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace flat_morphism_data

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {y_prime_lft : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType y_prime_lft]
  {S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma} {S' : nash_blowing_up_data k' Y' y_prime_lft}

private theorem eq_implies_pointwise_eq {A B : Scheme.{u}} {f g : A ⟶ B} (e : f = g) (a : A) :
    f a = g a := by
  rw [e]

@[reassoc]
theorem filtration_morphism_compatibility_reindex_filtration_pullback (F : flat_morphism_data S S') (j : ℕ) (hj : j < S'.edge_length)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    F.teichmuller_alg_hom (j + 1) (Nat.succ_le_of_lt hj) ≫ S.chain_from_embedding.val_tendsto_inf hσ =
      S'.tower_map_nash_blowing_up_tower j ≫ F.teichmuller_alg_hom j (le_of_lt hj) := by
  have hσ' : F.reindex j + 1 ≤ F.reindex (j + 1) := F.reindex_strictly_increasing j hj
  have key : S.chain_from_embedding.val_tendsto_inf hσ' ≫ S.tower_map_nash_blowing_up_tower (F.reindex j) = S.chain_from_embedding.val_tendsto_inf hσ := by
    rw [show S.tower_map_nash_blowing_up_tower (F.reindex j) = S.chain_from_embedding.val_tendsto_inf (Nat.le_succ (F.reindex j)) from
        S.chain_from_embedding.cosimplicial_object_succ_transition _, S.chain_from_embedding.cosimplicial_object_transition_compose]
  have hw := (F.cochain_pullback_square j hj hσ').w
  rw [Category.assoc, key] at hw
  exact hw

@[reassoc]
theorem reindex_succ_transition_commutes (F : flat_morphism_data S S') (j : ℕ) (hj : j < S'.edge_length)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    F.reindex_pullback_morphism (j + 1) (Nat.succ_le_of_lt hj) ≫ S.telescope_to_zero hσ =
      S'.subscheme_lift j ≫ F.reindex_pullback_morphism j (le_of_lt hj) := by
  have : Mono (S.tower_subscheme_inclusion (F.reindex j)) := inferInstance
  rw [← cancel_mono (S.tower_subscheme_inclusion (F.reindex j))]
  have e1 : (F.reindex_pullback_morphism (j + 1) (Nat.succ_le_of_lt hj) ≫ S.telescope_to_zero hσ) ≫
        S.tower_subscheme_inclusion (F.reindex j)
      = S'.tower_subscheme_inclusion (j + 1) ≫ (S'.tower_map_nash_blowing_up_tower j ≫ F.teichmuller_alg_hom j (le_of_lt hj)) := by
    rw [Category.assoc, S.transition_morphism_commutes_with_embedding, ← Category.assoc, F.reindex_pullback_commutes,
      Category.assoc, F.filtration_morphism_compatibility_reindex_filtration_pullback j hj hσ]
  have e2 : (S'.subscheme_lift j ≫ F.reindex_pullback_morphism j (le_of_lt hj)) ≫ S.tower_subscheme_inclusion (F.reindex j)
      = S'.tower_subscheme_inclusion (j + 1) ≫ (S'.tower_map_nash_blowing_up_tower j ≫ F.teichmuller_alg_hom j (le_of_lt hj)) := by
    rw [Category.assoc, F.reindex_pullback_commutes, ← Category.assoc, S'.subscheme_lift_commutes, Category.assoc]
  rw [e1, e2]

@[reassoc]
theorem coprod_inr_commutes_with_morphism (F : flat_morphism_data S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.edge_length) :
    (coprod.inr : S'.partial_sup_colimit j ⟶ S'.tower_step j) ≫ F.coprod_map_def j hj =
      F.truncation_morphism j hj ≫
        (coprod.inr : S.partial_sup_colimit (F.reindex j) ⟶ S.tower_step (F.reindex j)) := by
  simp [flat_morphism_data.coprod_map_def]

private theorem face_map_commutes_with_F (F : flat_morphism_data S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.edge_length)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    S'.cover_map_nash_blowing_up_tower j ≫ F.coprod_map_def j (le_of_lt hj) =
      F.coprod_map_def (j + 1) (Nat.succ_le_of_lt hj) ≫ S.coproduct_projection hσ := by
  apply coprod.hom_ext
  · have e1 : (coprod.inl : S'.tower_subscheme (j + 1) ⟶ S'.tower_step (j + 1)) ≫
          (S'.cover_map_nash_blowing_up_tower j ≫ F.coprod_map_def j (le_of_lt hj))
        = S'.subscheme_lift j ≫ F.reindex_pullback_morphism j (le_of_lt hj) ≫ coprod.inl := by
      rw [← Category.assoc, S'.left_inclusion_commutes_with_transition, Category.assoc, F.coprod_map_inl_compat]
    have e2 : (coprod.inl : S'.tower_subscheme (j + 1) ⟶ S'.tower_step (j + 1)) ≫
          (F.coprod_map_def (j + 1) (Nat.succ_le_of_lt hj) ≫ S.coproduct_projection hσ)
        = S'.subscheme_lift j ≫ F.reindex_pullback_morphism j (le_of_lt hj) ≫ coprod.inl := by
      rw [← Category.assoc, F.coprod_map_inl_compat, Category.assoc, S.left_inclusion_commutes_with_projection,
        ← Category.assoc, F.reindex_succ_transition_commutes j hj hσ, Category.assoc]
    rw [e1, e2]
  · apply S'.coproduct_epimality_S (j + 1)
    intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
    · have h1 := F.coprod_map_inr_compat (j + 1) (Nat.succ_le_of_lt hj) s hs
      have h4 := F.coprod_map_inr_compat j (le_of_lt hj) s hlt
      have h2 := S.inclusion_composed_with_transition (F.reindex_strictly_monotone_reindex_filtration_pullback_3 hlt (le_of_lt hj)) hσ
      have h3 := S.commutation_inr_transition hσ
      have reduction_coordinate_height_dichotomy := S'.coprod_left_right_commutes_postcompose j (F.coprod_map_def j (le_of_lt hj))
      rw [reassoc_of% h1, ← h2]
      rw [S'.face_map_decomposition s j hlt]
      simp only [Category.assoc]
      rw [reduction_coordinate_height_dichotomy, h4, h3]
    · subst heq
      have h1 := F.coprod_map_inr_compat (s + 1) (Nat.succ_le_of_lt hj) s hs
      rw [reassoc_of% h1, S.commutation_inr_composition hσ (le_refl (F.reindex s))
          (F.reindex_strictly_increasing s hj), S.transition_morphism_refl_is_id]
      rw [S'.top_face_map_is_inclusion s]
      simp only [Category.id_comp]
      rw [S'.right_inclusion_commutes_with_transition_postcomposed s (F.coprod_map_def s (le_of_lt hj)),
        F.coprod_map_inl_compat, F.pullback_morphism_commutes_postcompose s hj coprod.inl]

private theorem is_comap (F : flat_morphism_data S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (i : ℕ) (hi : i < S'.edge_length) :
    S'.ideal_sheaf_data_def i = (S.ideal_sheaf_data_def (F.reindex i)).comap (F.coprod_map_def i hi.le) := by
  apply ideal_sheaf_smooth_resolution.ideal_sheaf_coproduct_eq_of_comap_eq
  · have l1 : (S'.ideal_sheaf_data_def i).comap
        (coprod.inl : S'.tower_subscheme i ⟶ S'.tower_step i) = S'.kernel_ideal_sheaf i := by
      rw [S'.ideal_sheaf_data_unfold, ideal_sheaf_smooth_resolution.coprod_inl_ker_comap_eq_ker,
        Scheme.IdealSheafData.ker_subschemeι]
    have q_times_H1_times_exp_le_H1_pi : (S.ideal_sheaf_data_def (F.reindex i)).comap
        (coprod.inl : S.tower_subscheme (F.reindex i) ⟶ S.tower_step (F.reindex i))
        = S.kernel_ideal_sheaf (F.reindex i) := by
      rw [S.ideal_sheaf_data_unfold, ideal_sheaf_smooth_resolution.coprod_inl_ker_comap_eq_ker,
        Scheme.IdealSheafData.ker_subschemeι]
    rw [l1, ← Scheme.IdealSheafData.comap_comp, F.coprod_map_inl_compat,
      Scheme.IdealSheafData.comap_comp, q_times_H1_times_exp_le_H1_pi, ← F.filtration_radical_compat i hi]
  · have r1 : (S'.ideal_sheaf_data_def i).comap
        (coprod.inr : S'.partial_sup_colimit i ⟶ S'.tower_step i) = ⊤ := by
      rw [S'.ideal_sheaf_data_unfold]
      exact ideal_sheaf_smooth_resolution.coprod_inl_kernel_comap_inr_via_composed _
    rw [r1, ← Scheme.IdealSheafData.comap_comp, F.coprod_inr_commutes_with_morphism,
      Scheme.IdealSheafData.comap_comp, S.ideal_sheaf_data_unfold,
      ideal_sheaf_smooth_resolution.coprod_inl_kernel_comap_inr_via_composed]
    simp

private theorem center_comap_is_top (F : flat_morphism_data S S') (h : S.tower_center_condition) (i : ℕ)
    (hi : i < S.edge_length) (vanishing_set_empty : ∀ j, j < S'.edge_length → F.reindex j ≠ i) :
    ((S.mk_tower_structure h).center i).comap (pullback.snd F.away_localization_lift_localization_and_integral_closure ((S.mk_tower_structure h).stratum_inclusion i)) = ⊤ := by
  rw [ideal_sheaf_smooth_resolution.nash_blowing_up_data.center_eq_base]
  apply ideal_sheaf_smooth_resolution.comap_top_of_disjoint_support
  intro x hx
  rw [S.ideal_sheaf_data_unfold] at hx
  have hmem : (pullback.snd F.away_localization_lift_localization_and_integral_closure ((S.mk_tower_structure h).stratum_inclusion i)) x ∈
      closure (Set.range
        (⇑((S.kernel_ideal_sheaf i).subschemeι ≫
          (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i)))) := by
    rw [← Scheme.Hom.support_ker]
    exact hx
  have hrange : Set.range
        (⇑((S.kernel_ideal_sheaf i).subschemeι ≫ (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i)))
      ⊆ (⇑(coprod.inl : S.tower_subscheme i ⟶ S.tower_step i)) ''
        (↑(S.kernel_ideal_sheaf i).support : Set (S.tower_subscheme i)) := by
    rintro y ⟨t, rfl⟩
    refine ⟨(S.kernel_ideal_sheaf i).subschemeι t, ?_, (Scheme.Hom.comp_apply _ _ t).symm⟩
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self t
  have hce : Topology.IsClosedEmbedding
      (⇑(coprod.inl : S.tower_subscheme i ⟶ S.tower_step i)) :=
    AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
      (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i)
  have support_is_closed : IsClosed (↑(S.kernel_ideal_sheaf i).support : Set (S.tower_subscheme i)) :=
    (S.kernel_ideal_sheaf i).support.2
  have hclosed : IsClosed ((⇑(coprod.inl : S.tower_subscheme i ⟶ S.tower_step i)) ''
      (↑(S.kernel_ideal_sheaf i).support : Set (S.tower_subscheme i))) :=
    hce.isClosedMap _ support_is_closed
  obtain ⟨a, ha, hax⟩ := (closure_minimal hrange hclosed) hmem
  have main_implication_one_holds_number_theoretic_transfer : (S.tower_subscheme_inclusion i) a ∈ (↑(S.center_ideal_data i).support : Set (S.step_three i)) :=
    S.support_subset_preimage i ha
  set b := (pullback.fst F.away_localization_lift_localization_and_integral_closure ((S.mk_tower_structure h).stratum_inclusion i)) x with hb
  have h_nilpotent_3 := eq_implies_pointwise_eq (pullback.condition (f := F.away_localization_lift_localization_and_integral_closure)
    (g := (S.mk_tower_structure h).stratum_inclusion i)) x
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h_nilpotent_3
  have second_component_3 : ((S.mk_tower_structure h).stratum_inclusion i) ((coprod.inl : S.tower_subscheme i ⟶ S.tower_step i) a)
      = (S.stage_map_to_Y_nash_blowing_up_tower i) a :=
    eq_implies_pointwise_eq (ideal_sheaf_smooth_resolution.commutation_inl_with_projection S h i) a
  have h_next_component := eq_implies_pointwise_eq F.is_pullback_sq_2.w b
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h_next_component
  have hae := eq_implies_pointwise_eq (S.stage_map_commutes_with_emb i) a
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hae
  have h_step : F.ambient_map (S'.emb b) = (S.chain_from_embedding.stratum_inclusion i) ((S.tower_subscheme_inclusion i) a) := by
    rw [← h_next_component, ← hae, ← second_component_3, hax, ← h_nilpotent_3]
  obtain ⟨z, coordinate_satisfies_H, hz2⟩ :=
    Scheme.Pullback.exists_preimage_pullback (S'.emb b) ((S.tower_subscheme_inclusion i) a) h_step
  have hcs := F.reindex_injective i hi (fun j hj => vanishing_set_empty j hj)
    (pullback F.ambient_map (S.chain_from_embedding.stratum_inclusion i))
    (pullback.snd F.ambient_map (S.chain_from_embedding.stratum_inclusion i))
    (pullback.fst F.ambient_map (S.chain_from_embedding.stratum_inclusion i))
    ((IsPullback.of_hasPullback F.ambient_map (S.chain_from_embedding.stratum_inclusion i)).flip)
  have norm_nonneg_z : (pullback.snd F.ambient_map (S.chain_from_embedding.stratum_inclusion i)) z ∈
      (S.center_ideal_data i).support := by
    rw [hz2]; exact main_implication_one_holds_number_theoretic_transfer
  have hz : z ∈ ((S.center_ideal_data i).comap
      (pullback.snd F.ambient_map (S.chain_from_embedding.stratum_inclusion i))).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact norm_nonneg_z
  rw [hcs] at hz
  simp at hz
  exact hz

private def iso_pullback_for_boundary (F : flat_morphism_data S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.tower_center_condition) (h' : S'.tower_center_condition)
    (i : ℕ) (hi : i ≤ (S'.mk_tower_structure h').length) :
    (S'.mk_tower_structure h').blowup_sequence_term i ≅ pullback F.away_localization_lift_localization_and_integral_closure ((S.mk_tower_structure h).stratum_inclusion (F.reindex i)) :=
  ((F.coprod_map_transition_pullback h h' i
    (by rwa [ideal_sheaf_smooth_resolution.nash_blowing_up_data.tower_structure_length] at hi)).flip).isoPullback

private theorem pullback_iso_hom_fst_eq (F : flat_morphism_data S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.tower_center_condition) (h' : S'.tower_center_condition)
    (i : ℕ) (hi : i ≤ (S'.mk_tower_structure h').length) :
    (F.iso_pullback_for_boundary h h' i hi).hom ≫ pullback.fst F.away_localization_lift_localization_and_integral_closure ((S.mk_tower_structure h).stratum_inclusion (F.reindex i))
      = (S'.mk_tower_structure h').stratum_inclusion i :=
  IsPullback.isoPullback_hom_fst _

private theorem pullback_iso_hom_snd_eq (F : flat_morphism_data S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.tower_center_condition) (h' : S'.tower_center_condition)
    (i : ℕ) (hi : i ≤ (S'.mk_tower_structure h').length) :
    (F.iso_pullback_for_boundary h h' i hi).hom ≫ pullback.snd F.away_localization_lift_localization_and_integral_closure ((S.mk_tower_structure h).stratum_inclusion (F.reindex i))
      = F.coprod_map_def i (by rwa [ideal_sheaf_smooth_resolution.nash_blowing_up_data.tower_structure_length] at hi) :=
  IsPullback.isoPullback_hom_snd _

theorem boundary_morphism_exists (F : flat_morphism_data S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.tower_center_condition) (h' : S'.tower_center_condition) :
    weak_morphism_implication F.away_localization_lift_localization_and_integral_closure (S'.mk_tower_structure h') (S.mk_tower_structure h) := by
  refine ⟨F.reindex, fun i hi => F.iso_pullback_for_boundary h h' i hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [ideal_sheaf_smooth_resolution.nash_blowing_up_data.tower_structure_length] at hi ⊢
    exact F.reindex_bounded i hi
  · intro i j hj hij
    rw [ideal_sheaf_smooth_resolution.nash_blowing_up_data.tower_structure_length] at hj
    exact F.reindex_strictly_monotone_reindex_filtration_pullback_2 hij hj
  · rw [ideal_sheaf_smooth_resolution.nash_blowing_up_data.tower_structure_length, ideal_sheaf_smooth_resolution.nash_blowing_up_data.tower_structure_length]
    exact F.h_edge_length_eq
  · intro i hi hns
    have hi' : i < S.edge_length := by rwa [ideal_sheaf_smooth_resolution.nash_blowing_up_data.tower_structure_length] at hi
    have vanishing_set_empty : ∀ j, j < S'.edge_length → F.reindex j ≠ i := by
      intro j hj he
      exact hns ⟨j, by rwa [ideal_sheaf_smooth_resolution.nash_blowing_up_data.tower_structure_length], he⟩
    rintro ⟨x, hx⟩
    rw [F.center_comap_is_top h i hi' vanishing_set_empty] at hx
    simp at hx
    exact hx
  · intro i hi
    exact F.pullback_iso_hom_fst_eq h h' i hi
  · intro i hi hr
    have hi' : i < S'.edge_length := by rwa [ideal_sheaf_smooth_resolution.nash_blowing_up_data.tower_structure_length] at hi
    apply pullback.hom_ext
    · rw [Category.assoc, F.pullback_iso_hom_fst_eq, Category.assoc,
        blowup_sequence.pullback_fst_naturality, F.pullback_iso_hom_fst_eq,
        blowup_sequence.cosimplicial_object_succ_transition, blowup_sequence.stratum_inclusion_compat]
    · rw [Category.assoc, F.pullback_iso_hom_snd_eq, Category.assoc,
        blowup_sequence.pullback_snd_naturality, ← Category.assoc, F.pullback_iso_hom_snd_eq,
        ideal_sheaf_smooth_resolution.component_zero_eq, ideal_sheaf_smooth_resolution.transition_map_eq]
      exact F.face_map_commutes_with_F i hi' hr
  · intro i hi
    have hi' : i < S'.edge_length := by rwa [ideal_sheaf_smooth_resolution.nash_blowing_up_data.tower_structure_length] at hi
    rw [F.pullback_iso_hom_snd_eq, ideal_sheaf_smooth_resolution.nash_blowing_up_data.center_eq_base, ideal_sheaf_smooth_resolution.nash_blowing_up_data.center_eq_base]
    exact F.is_comap i hi'

theorem morphism_exists (F : flat_morphism_data S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.tower_center_condition) (h' : S'.tower_center_condition) :
    stratification_lift F.away_localization_lift_localization_and_integral_closure (S'.to_scheme_morphism h') (S.to_scheme_morphism h) :=
  (F.boundary_morphism_exists h h').weak_morphism_implies_morphism

end flat_morphism_data

end ideal_sheaf_smooth_resolution

end
