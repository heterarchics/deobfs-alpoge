import Mathlib
import Background.pushforward_ideal_filtration
import Background.smooth_invariant_properties
import Background.koszul_transition_maps
import Background.recursive_pullback_tower
import Background.pullback_flat_equivalence
import Background.scheme_tower_limits
import Background.scheme_open_cover_reduced
import Background.etale_reduced_pullback
import Background.scheme_iso_vanishing_ideal
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem flat_quasiconvex_descendant {Y W V : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (r : V ⟶ pullback g g) [AlgebraicGeometry.Flat r]
    [AlgebraicGeometry.Surjective r] (t : blowup_sequence W) (u : blowup_sequence V)
    (h1 : morphism_respects_complexes (r ≫ pullback.fst g g) u t)
    (h2 : morphism_respects_complexes (r ≫ pullback.snd g g) u t) :
    ∃ B : blowup_sequence Y, morphism_respects_complexes g t B := by
  have hA : morphism_respects_complexes (pullback.fst g g) (t.pullback_koszul_complex (pullback.fst g g)) t :=
    pullback_sequence_relation t (pullback.fst g g)
  have hC : morphism_respects_complexes (pullback.snd g g) (t.pullback_koszul_complex (pullback.snd g g)) t :=
    pullback_sequence_relation t (pullback.snd g g)
  have h_twenty_over_r_lt_a : morphism_respects_complexes r ((t.pullback_koszul_complex (pullback.fst g g)).pullback_koszul_complex r)
      (t.pullback_koszul_complex (pullback.fst g g)) :=
    pullback_sequence_relation (t.pullback_koszul_complex (pullback.fst g g)) r
  have cramer_rule_det : morphism_respects_complexes r ((t.pullback_koszul_complex (pullback.snd g g)).pullback_koszul_complex r)
      (t.pullback_koszul_complex (pullback.snd g g)) :=
    pullback_sequence_relation (t.pullback_koszul_complex (pullback.snd g g)) r
  have e1 : u.filtration_isomorphic ((t.pullback_koszul_complex (pullback.fst g g)).pullback_koszul_complex r) :=
    h1.unique_2 (h_twenty_over_r_lt_a.comp hA)
  have e2 : u.filtration_isomorphic ((t.pullback_koszul_complex (pullback.snd g g)).pullback_koszul_complex r) :=
    h2.unique_2 (cramer_rule_det.comp hC)
  exact exists_tower_under_pullback_condition g t
    (morphism_respects_complexes.main_iteration_to h_twenty_over_r_lt_a cramer_rule_det (e1.symm.trans e2))

private theorem flat_surjective_compatibility_transitivity {X X' V : Scheme.{u}} (φ : X' ⟶ X)
    [AlgebraicGeometry.Flat φ] (α : V ⟶ X') [AlgebraicGeometry.Flat α]
    [AlgebraicGeometry.Surjective α] (s : blowup_sequence X') (B : blowup_sequence X) (u : blowup_sequence V)
    (h1 : morphism_respects_complexes α u s) (h2 : morphism_respects_complexes (α ≫ φ) u B) :
    morphism_respects_complexes φ s B := by
  have hbc : morphism_respects_complexes φ (B.pullback_koszul_complex φ) B := pullback_sequence_relation B φ
  have h_respects_complexes_3 : morphism_respects_complexes α ((B.pullback_koszul_complex φ).pullback_koszul_complex α) (B.pullback_koszul_complex φ) :=
    pullback_sequence_relation (B.pullback_koszul_complex φ) α
  have e : u.filtration_isomorphic ((B.pullback_koszul_complex φ).pullback_koszul_complex α) := h2.unique_2 (h_respects_complexes_3.comp hbc)
  exact hbc.tower_morphism_iso_source (morphism_respects_complexes.main_iteration_to h1 h_respects_complexes_3 e).symm

theorem resolution_from_center_condition (R : smooth_invariant_family_universe.{u})
    (hR : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y] (i : ℕ),
      i < (R k Y p).length → (R k Y p).center i ≠ ⊤) :
    smooth_invariant_admits_centers R := by
  intro hcover k hk transition_matrix_existence Y p h_transition_matrix transition_matrix hpred
  have : AlgebraicGeometry.IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace ↥(Spec (CommRingCat.of k)) := inferInstance
  have : CompactSpace ↥Y := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨ι, hι, U, h_affine_open_5, h_cover_4⟩ := finite_affine_open_cover_of_compact Y
  have : AlgebraicGeometry.IsAffine (disjoint_union_of_opens Y U) := isAffine_of_affine_open_cover Y U h_affine_open_5
  have : CompactSpace ↥(disjoint_union_of_opens Y U) := inferInstance
  have : AlgebraicGeometry.Surjective (disjoint_union_to_scheme_morphism Y U) :=
    cover_morphism_surjective Y U h_cover_4
  obtain ⟨V, sV, r, h_affine_open_4, h_subspace, h_property_4, h_submodule_2, h_frobenius_prop, h_extra_54, hrq⟩ :=
    etale_covering_exists Y p U h_affine_open_5 (disjoint_union_of_opens Y U)
      (disjoint_union_to_scheme_morphism Y U ≫ p) (disjoint_union_to_scheme_morphism Y U) rfl
  have : AlgebraicGeometry.Etale
      (r ≫ pullback.fst (disjoint_union_to_scheme_morphism Y U) (disjoint_union_to_scheme_morphism Y U)) :=
    etale_composed_with_pullback_fst Y U (disjoint_union_of_opens Y U) (disjoint_union_to_scheme_morphism Y U) V r
  have : AlgebraicGeometry.Etale
      (r ≫ pullback.snd (disjoint_union_to_scheme_morphism Y U) (disjoint_union_to_scheme_morphism Y U)) :=
    etale_composed_with_pullback_snd Y U (disjoint_union_of_opens Y U) (disjoint_union_to_scheme_morphism Y U) V r
  have : AlgebraicGeometry.Surjective
      (r ≫ pullback.fst (disjoint_union_to_scheme_morphism Y U) (disjoint_union_to_scheme_morphism Y U)) :=
    surjective_composed_with_pullback_fst Y U h_cover_4 (disjoint_union_of_opens Y U)
      (disjoint_union_to_scheme_morphism Y U) V r
  have : AlgebraicGeometry.Surjective
      (r ≫ pullback.snd (disjoint_union_to_scheme_morphism Y U) (disjoint_union_to_scheme_morphism Y U)) :=
    surjective_snd_of_surjective_pullback_to_cover Y U (disjoint_union_of_opens Y U)
      (disjoint_union_to_scheme_morphism Y U) V r
  have integral_valued_implies_bounded_denominator : (r ≫ pullback.fst (disjoint_union_to_scheme_morphism Y U) (disjoint_union_to_scheme_morphism Y U)) ≫
      (disjoint_union_to_scheme_morphism Y U ≫ p) = sV := by
    rw [Category.assoc]
    exact hrq
  have norm_inv_two_rat_le_one : (r ≫ pullback.snd (disjoint_union_to_scheme_morphism Y U) (disjoint_union_to_scheme_morphism Y U)) ≫
      (disjoint_union_to_scheme_morphism Y U ≫ p) = sV := by
    have h := pullback_fst_snd_commute Y U (disjoint_union_of_opens Y U)
      (disjoint_union_to_scheme_morphism Y U) V r
    have h3 := congrArg (fun m => m ≫ p) h
    simp only [Category.assoc] at h3
    rw [Category.assoc, ← h3]
    exact hrq
  have height_eq_one_when_in_ring := hcover k (disjoint_union_of_opens Y U) V (disjoint_union_to_scheme_morphism Y U ≫ p) sV
    (r ≫ pullback.fst (disjoint_union_to_scheme_morphism Y U) (disjoint_union_to_scheme_morphism Y U)) integral_valued_implies_bounded_denominator
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have algebraic_integral_closure_valuation_characterization := hcover k (disjoint_union_of_opens Y U) V (disjoint_union_to_scheme_morphism Y U ≫ p) sV
    (r ≫ pullback.snd (disjoint_union_to_scheme_morphism Y U) (disjoint_union_to_scheme_morphism Y U)) norm_inv_two_rat_le_one
    (fun y => AlgebraicGeometry.Surjective.surj y)
  obtain ⟨B, hB⟩ := flat_quasiconvex_descendant (disjoint_union_to_scheme_morphism Y U) r
    (R k (disjoint_union_of_opens Y U) (disjoint_union_to_scheme_morphism Y U ≫ p)) (R k V sV) height_eq_one_when_in_ring algebraic_integral_closure_valuation_characterization
  refine ⟨B, hB.center_ne_top_preserved_under_map
    (fun i hi => hR k (disjoint_union_of_opens Y U) (disjoint_union_to_scheme_morphism Y U ≫ p) i hi), ?_⟩
  intro W' q' h_witness_74 h_extra_hyp2 h_phi h_last_hypothesis_2 φ h_phi_8 h_valuation_ctrl arg_2
  have : AlgebraicGeometry.Surjective φ := ⟨arg_2⟩
  obtain ⟨V', h_v_exists_5, r', h_v_exists_2, h_aux_condition, h_house_cond, decomposition_prop, h_decomp_3, h_subspace_component, h_last_component_9⟩ :=
    etale_covering_exists Y p U h_affine_open_5 W' q' φ h_valuation_ctrl
  have : AlgebraicGeometry.Etale (r' ≫ pullback.fst φ (disjoint_union_to_scheme_morphism Y U)) :=
    etale_composed_with_pullback_fst Y U W' φ V' r'
  have : AlgebraicGeometry.Etale (r' ≫ pullback.snd φ (disjoint_union_to_scheme_morphism Y U)) :=
    etale_composed_with_pullback_snd Y U W' φ V' r'
  have : AlgebraicGeometry.Surjective (r' ≫ pullback.fst φ (disjoint_union_to_scheme_morphism Y U)) :=
    surjective_composed_with_pullback_fst Y U h_cover_4 W' φ V' r'
  have : AlgebraicGeometry.Surjective (r' ≫ pullback.snd φ (disjoint_union_to_scheme_morphism Y U)) :=
    surjective_snd_of_surjective_pullback_to_cover Y U W' φ V' r'
  have hα : (r' ≫ pullback.fst φ (disjoint_union_to_scheme_morphism Y U)) ≫ q' = h_v_exists_5 := by
    rw [Category.assoc]
    exact h_last_component_9
  have hβ : (r' ≫ pullback.snd φ (disjoint_union_to_scheme_morphism Y U)) ≫ (disjoint_union_to_scheme_morphism Y U ≫ p) = h_v_exists_5 := by
    have h := pullback_fst_snd_commute Y U W' φ V' r'
    have h3 := congrArg (fun m => m ≫ p) h
    simp only [Category.assoc] at h3
    rw [Category.assoc, ← h3, h_valuation_ctrl]
    exact h_last_component_9
  have hu1 := hcover k W' V' q' h_v_exists_5 (r' ≫ pullback.fst φ (disjoint_union_to_scheme_morphism Y U)) hα
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have hu2 := hcover k (disjoint_union_of_opens Y U) V' (disjoint_union_to_scheme_morphism Y U ≫ p) h_v_exists_5
    (r' ≫ pullback.snd φ (disjoint_union_to_scheme_morphism Y U)) hβ
    (fun y => AlgebraicGeometry.Surjective.surj y)
  have h_comp_eq_4 : (r' ≫ pullback.fst φ (disjoint_union_to_scheme_morphism Y U)) ≫ φ
      = (r' ≫ pullback.snd φ (disjoint_union_to_scheme_morphism Y U)) ≫ disjoint_union_to_scheme_morphism Y U := by
    simp only [Category.assoc]
    exact pullback_fst_snd_commute Y U W' φ V' r'
  have hfin : morphism_respects_complexes ((r' ≫ pullback.fst φ (disjoint_union_to_scheme_morphism Y U)) ≫ φ)
      (R k V' h_v_exists_5) B := by
    rw [h_comp_eq_4]
    exact hu2.comp hB
  exact flat_surjective_compatibility_transitivity φ (r' ≫ pullback.fst φ (disjoint_union_to_scheme_morphism Y U))
    (R k W' q') B (R k V' h_v_exists_5) hu1 hfin

end ideal_sheaf_smooth_resolution

end
