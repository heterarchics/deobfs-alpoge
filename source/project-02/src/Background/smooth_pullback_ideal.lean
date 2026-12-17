import Mathlib
import Background.blowup_factorization
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.closed_immersion_pullback
import Background.list_take_sheaf_equiv
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.blowup_noetherian_preservation
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.scheme_dim_invariant
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_boundary_tower

theorem smooth_pullback_base_change (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S) (hpb : IsPullback σ' ψ φ σ) (hφ : AlgebraicGeometry.Smooth φ) :
    AlgebraicGeometry.Smooth ψ :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) hpb hφ

theorem comap_surjective_nontrivial_ideal (X Y : Scheme.{u}) (h : Y ⟶ X)
    [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData) (morphism_evaluation_at_points : Z ≠ ⊤) : Z.comap h ≠ ⊤ := by
  intro hc
  have hsupp : ((Z.comap h).support : Set Y) = ∅ :=
    (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty (Z.comap h)).1 hc
  have kernel_nonzero : ((Z.support : Set X)).Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun he =>
      morphism_evaluation_at_points ((AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty Z).2 he)
  obtain ⟨x, hx⟩ := kernel_nonzero
  obtain ⟨y, rfl⟩ := AlgebraicGeometry.Surjective.surj (f := h) x
  have hy0 : y ∉ ((Z.comap h).support : Set Y) := by
    rw [hsupp]
    simp
  have hy : ideal_sheaf_smooth_resolution.stalk_ideal (Z.comap h) y = ⊤ := by
    by_contra hcon
    exact hy0 ((ideal_sheaf_smooth_resolution.mem_support_iff_stalk_ne_top _ _).2 hcon)
  rw [ideal_sheaf_smooth_resolution.ideal_sheaf_comap_stalk_eq] at hy
  have coord_ne_zero : ideal_sheaf_smooth_resolution.stalk_ideal Z (h.base y) ≠ ⊤ :=
    (ideal_sheaf_smooth_resolution.mem_support_iff_stalk_ne_top _ _).1 hx
  have hle := IsLocalRing.le_maximalIdeal coord_ne_zero
  have hsub := (Ideal.map_mono (f := (h.stalkMap y).hom) hle).trans
    (IsLocalRing.map_maximalIdeal_le (h.stalkMap y).hom)
  rw [hy] at hsub
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 hsub)

theorem ideal_comap_smooth_commutes (T : torsion_data.{u}) (hV : T.good_hypotheses) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (_hq : h ≫ T.stratum_inclusion = q) (m : ℕ) :
    ideal_sheaf_vanishing_set (T.ideal.comap h) m = ⇑h ⁻¹' ideal_sheaf_vanishing_set T.ideal m := by
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.stratum_inclusion := hV.smooth
  exact ideal_sheaf_smooth_resolution.smooth_comap_ideal_sheaf_sing_locus_pullback T.base T.stratum_inclusion h T.ideal m

private theorem boundary_extend_idempotent (T : torsion_data.{u})
    (E F : List T.scheme.IdealSheafData) :
    (T.set_boundary E).set_boundary F = T.set_boundary F := rfl

private theorem boundary_extend_preserves_property (S : torsion_data.{u})
    (E : List S.scheme.IdealSheafData) (h_sup_le_sup : torsion_data.equivalent_non_top S.boundary E)
    (hV : (S.set_boundary E).good_hypotheses) : S.good_hypotheses := by
  have h1 : ((S.set_boundary E).set_boundary S.boundary).good_hypotheses :=
    torsion_data.trivial_instance_boundary_preservation _ _ hV h_sup_le_sup.symm
  rw [boundary_extend_idempotent, torsion_data.extend_roundtrip_id] at h1
  exact h1

theorem pullback_boundary_extend_preserves_property :
    ∀ (T : torsion_data.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
      (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData),
      torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E' →
        ((T.pullback_structure Y q h).set_boundary E').good_hypotheses → (T.pullback_structure Y q h).good_hypotheses := by
  intro T Y q h E' h_sup_le_sup hV
  exact boundary_extend_preserves_property (T.pullback_structure Y q h) E' h_sup_le_sup hV

theorem ideal_comap_smooth_indexed_agreement
    {hres : existence_of_factorization_through_closed_immersion.{u}} {hno : noetherian_preservation_prop.{u}}
    (second_deriv_bound_2 : resolution_inductive_conditions hres hno)
    (h_good_hypotheses_10 : ∀ (T : torsion_data.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
      (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData),
      torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E' →
        ((T.pullback_structure Y q h).set_boundary E').good_hypotheses → (T.pullback_structure Y q h).good_hypotheses) :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
        ∀ (E' : List Y.IdealSheafData),
          torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (h_j_le_e : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.pullback_structure Y q h).boundary →
            ((T.pullback_structure Y q h).set_boundary E').good_hypotheses →
              boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e =
                (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h := by
  intro T hV Y q h aeval_homogeneous_scaling_span_integrality_transcendence hq E' h_sup_le_sup j hj h_j_le_e h_intro_134 hV'
  have : AlgebraicGeometry.Smooth h := aeval_homogeneous_scaling_span_integrality_transcendence
  have hj' : j < (T.pullback_structure Y q h).boundary.length := by
    simpa [torsion_data.pullback_boundary] using hj
  have auxiliary_inequality_main_result : (T.pullback_structure Y q h).good_hypotheses := h_good_hypotheses_10 T Y q h E' h_sup_le_sup hV'
  rw [pullback_eq T j Y q h E' h_j_le_e hj' h_intro_134]
  exact second_deriv_bound_2.good_hypotheses_implies T hV Y q h hq auxiliary_inequality_main_result j hj hj'

theorem ideal_comap_smooth_indexed_agreement_no_hno {hres : existence_of_factorization_through_closed_immersion.{u}}
    {hno : noetherian_preservation_prop.{u}} (second_deriv_bound_2 : resolution_inductive_conditions hres hno) :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
        ∀ (E' : List Y.IdealSheafData),
          torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (h_j_le_e : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.pullback_structure Y q h).boundary →
            ((T.pullback_structure Y q h).set_boundary E').good_hypotheses →
              boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e =
                (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h :=
  ideal_comap_smooth_indexed_agreement second_deriv_bound_2
    pullback_boundary_extend_preserves_property

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution
