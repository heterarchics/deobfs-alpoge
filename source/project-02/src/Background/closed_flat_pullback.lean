import Mathlib
import Background.proper_ideal_sheaf_cover
import Background.blowup_factorization
import Background.noetherian_preservation
import Background.filtration_nontrivial_index
import Background.pushforward_ideal_filtration
import Background.cosimplicial_transitions
import Background.koszul_transition_maps
import Background.ideal_sheaf_support_5
import Background.pullback_naturality
import Background.scheme_tower_limits
import Background.ideal_sheaf_immersion_2
import Background.closed_immersion_kernel
import Background.pullback_flat_smoothing
import Background.tower_morphism_fundamentals
import Background.diagram_sequence_construction
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem closed_immersion_flat_pullback_relation_a
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    {X Y S S' : Scheme.{u}} (ι : S ⟶ X) (ι' : S' ⟶ Y) (h : Y ⟶ X) (h' : S' ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι']
    [AlgebraicGeometry.Flat h]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (hsq : IsPullback ι' h' h ι)
    (s : scheme_tower S) (s' : scheme_tower S')
    (hs : s.proper_subscheme_condition) (hs' : s'.proper_subscheme_condition)
    (hpb : morphism_respects_complexes h' s'.to_sphereLike s.to_sphereLike) :
    morphism_respects_complexes h (lifted_filtration_ideal_sheaf_smooth_resolution ι' s' hres hno hs').to_sphereLike
      (lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike := by
  have hstrict : morphism_respects_complexes h
      (((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).pullback_koszul_complex h)
      ((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike) :=
    pullback_sequence_relation ((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike) h
  have hN : ∀ i : ℕ, i ≤ ((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).length →
      AlgebraicGeometry.IsLocallyNoetherian (((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).blowup_sequence_term i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian (((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).blowup_sequence_term i) :=
      lifted_filtration_noetherian ι s hres hno hs i hi
    infer_instance
  have hN' : ∀ i : ℕ, i ≤ (((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).pullback_koszul_complex h).length →
      AlgebraicGeometry.IsLocallyNoetherian
        ((((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).pullback_koszul_complex h).blowup_sequence_term i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian
        ((((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).pullback_koszul_complex h).blowup_sequence_term i) :=
      filtration_term_noetherian
        (((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).pullback_koszul_complex h) i hi
    infer_instance
  have filtration_descends_3 : filtration_descends_along_closed_immersion ι' s'.to_sphereLike
      (((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).pullback_koszul_complex h) :=
    filtration_descends_along_closed_immersion.formal_smoothing_pullback_stable ι ι' h h' hsq s.to_sphereLike
      ((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike) s'.to_sphereLike
      (((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).pullback_koszul_complex h) hN hN'
      (lifted_filtration_preserves_property ι s hres hno hs) hpb hstrict
  have hequiv : ((((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).pullback_koszul_complex h)).filtration_isomorphic
      ((lifted_filtration_ideal_sheaf_smooth_resolution ι' s' hres hno hs').to_sphereLike) :=
    filtration_descends_along_closed_immersion.related_towers_are_equivalent ι' filtration_descends_3
      (lifted_filtration_preserves_property ι' s' hres hno hs')
  exact morphism_respects_complexes.tower_morphism_iso_source hstrict hequiv

theorem closed_immersion_flat_pullback_relation_b
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    {X Y S S' : Scheme.{u}} (ι : S ⟶ X) (ι' : S' ⟶ Y) (h : Y ⟶ X) (h' : S' ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsClosedImmersion ι']
    [AlgebraicGeometry.Flat h]
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    (hsq : IsPullback ι' h' h ι)
    (s : scheme_tower S) (s' : scheme_tower S')
    (hs : s.proper_subscheme_condition) (hs' : s'.proper_subscheme_condition)
    (hpb : stratification_lift h' s'.to_sphereLike s.to_sphereLike) :
    stratification_lift h (lifted_filtration_ideal_sheaf_smooth_resolution ι' s' hres hno hs').to_sphereLike
      (lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike := by
  have : AlgebraicGeometry.Flat h' := by
    rw [← hsq.isoPullback_hom_snd]
    infer_instance
  have h_morphism_respects_2 : morphism_respects_complexes h' (s.to_sphereLike.pullback_koszul_complex h') s.to_sphereLike :=
    pullback_sequence_relation s.to_sphereLike h'
  have hstrict : morphism_respects_complexes h
      (((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).pullback_koszul_complex h)
      ((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike) :=
    pullback_sequence_relation ((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike) h
  have hN : ∀ i : ℕ, i ≤ ((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).length →
      AlgebraicGeometry.IsLocallyNoetherian (((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).blowup_sequence_term i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian (((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).blowup_sequence_term i) :=
      lifted_filtration_noetherian ι s hres hno hs i hi
    infer_instance
  have hN' : ∀ i : ℕ, i ≤ (((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).pullback_koszul_complex h).length →
      AlgebraicGeometry.IsLocallyNoetherian
        ((((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).pullback_koszul_complex h).blowup_sequence_term i) := by
    intro i hi
    have : AlgebraicGeometry.IsNoetherian
        ((((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).pullback_koszul_complex h).blowup_sequence_term i) :=
      filtration_term_noetherian
        (((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).pullback_koszul_complex h) i hi
    infer_instance
  have filtration_descends_3 : filtration_descends_along_closed_immersion ι' (s.to_sphereLike.pullback_koszul_complex h')
      (((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).pullback_koszul_complex h) :=
    filtration_descends_along_closed_immersion.formal_smoothing_pullback_stable ι ι' h h' hsq s.to_sphereLike
      ((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike) (s.to_sphereLike.pullback_koszul_complex h')
      (((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).pullback_koszul_complex h) hN hN'
      (lifted_filtration_preserves_property ι s hres hno hs) h_morphism_respects_2 hstrict
  have h_filtration_2 : filtration_descends_along_closed_immersion ι' (s.to_sphereLike.pullback_koszul_complex h').cover_refinement
      ((((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).pullback_koszul_complex h)).cover_refinement :=
    lift_compatible_with_closed_immersion ι' (s.to_sphereLike.pullback_koszul_complex h')
      (((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).pullback_koszul_complex h) hN' filtration_descends_3
  have heq : ((s.to_sphereLike.pullback_koszul_complex h').cover_refinement).filtration_isomorphic s'.to_sphereLike :=
    stratification_lift.lift_equiv_unique h_morphism_respects_2.weak_morphism_implies_morphism hpb
  have filtration_descends_2 : filtration_descends_along_closed_immersion ι' s'.to_sphereLike
      ((((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).pullback_koszul_complex h)).cover_refinement :=
    filtration_descends_along_closed_immersion.closed_immersion_relation_left_equiv ι' heq h_filtration_2
  have filtration_isomorphic_2 : (((((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno hs).to_sphereLike).pullback_koszul_complex h)).cover_refinement).filtration_isomorphic
      ((lifted_filtration_ideal_sheaf_smooth_resolution ι' s' hres hno hs').to_sphereLike) :=
    filtration_descends_along_closed_immersion.related_towers_are_equivalent ι' filtration_descends_2
      (lifted_filtration_preserves_property ι' s' hres hno hs')
  exact stratification_lift.lift_equiv_trans hstrict.weak_morphism_implies_morphism filtration_isomorphic_2

end ideal_sheaf_smooth_resolution
