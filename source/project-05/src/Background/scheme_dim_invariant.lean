import Mathlib
import Background.blowup_factorization
import Background.cosimplicial_transitions
import Background.krull_dim_stalk_bounds
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_filter_shift
import Background.closed_immersion_pullback
import Background.krull_dimension_properties
import Background.generic_freeness_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem iso_invariant_of {X Y : Scheme.{u}} (e : X ≅ Y) :
    scheme_dim X = scheme_dim Y := by
  have f : ↥X ≃ₜ ↥Y := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)
  rw [scheme_dim_unfold, scheme_dim_unfold, homeomorphism_krull_dim_eq f]

theorem holds_ideal_sheaf_smooth_resolution_2 : dimension_bound_property_ideal_sheaf_smooth_resolution.{u} := by
  intro T hT s i
  induction i with
  | zero =>
      intro _
      exact le_of_eq (iso_invariant_of s.toblowup_sequence.isoZero)
  | succ n ih =>
      intro hi
      have hlt : n < s.toblowup_sequence.length := hi
      have hn : n ≤ s.toblowup_sequence.length := Nat.le_of_lt hlt
      have hvalid := torsion_data.good_hypotheses.step_three generic_freeness_condition_holds hT s n hn
      have hft : AlgebraicGeometry.LocallyOfFiniteType (s.composed_projection n) :=
        hvalid.locally_finite_type_13
      have hqc : AlgebraicGeometry.QuasiCompact (s.composed_projection n) :=
        hvalid.quasi_compact_hyp
      have h_regular_embedding_2 : locally_generated_by_chart (s.composed_projection n) (s.toblowup_sequence.center n) (s.boundary n) := by
        rw [tower_with_ideal_data.composed_projection_unfold]
        exact s.boundary_chart_satisfies_condition n hlt
      have hb : scheme_dim (s.toblowup_sequence.blowup_sequence_term (n + 1)) ≤ scheme_dim (s.toblowup_sequence.blowup_sequence_term n) :=
        quasi_compact_krull_dim_monotone (s.composed_projection n) (s.toblowup_sequence.blowup_sequence_step n)
          (s.toblowup_sequence.center n) (s.boundary n) h_regular_embedding_2
          (s.toblowup_sequence.cosimplicial_object_succ_center_commutative n hlt)
      exact le_trans hb (ih hn)

private theorem two_constructions_on_ideal_list_equal {X : Scheme.{u}} (E : List X.IdealSheafData) :
    torsion_data.filter_non_top E = filter_non_top_ideals_ideal_sheaf_smooth_resolution E := by
  unfold torsion_data.filter_non_top filter_non_top_ideals_ideal_sheaf_smooth_resolution
  apply List.filter_congr
  intro D _
  simp

namespace torsion_data

theorem trivial_instance_boundary_preservation : torsion_data.boundary_preservation_prop.{u} := by
  intro T E hV q_exists
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth T.stratum_inclusion := hV.smooth
  have h : filter_non_top_ideals_ideal_sheaf_smooth_resolution T.boundary = filter_non_top_ideals_ideal_sheaf_smooth_resolution E := by
    rw [← two_constructions_on_ideal_list_equal, ← two_constructions_on_ideal_list_equal]
    exact (torsion_data.equivalent_non_top_iff T.boundary E).mp q_exists
  exact ⟨hV.charZero, hV.locally_finite_type_13, hV.generic_preservation_2, hV.one_le_mult,
    hV.quasi_compact_hyp, hV.smooth,
    smooth_property_invariant_under_filter T.stratum_inclusion T.boundary E h hV.tale_covering_3⟩

end torsion_data

end ideal_sheaf_smooth_resolution

end
