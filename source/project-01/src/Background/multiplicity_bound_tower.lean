import Mathlib
import Background.cosimplicial_transitions
import Background.ideal_sheaf_operations
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_support_7
import Background.ideal_order_pullback_bound
import Background.stalk_ideal_germ
import Background.generic_freeness_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

theorem multiplicity_bound_chain (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (add_order_eq_n_2 : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)) (s : T.ultrafilter_limit_homomorphism) :
    ∀ (i : ℕ), i ≤ s.toblowup_sequence.length →
      ∀ x : ↥(s.toblowup_sequence.blowup_sequence_term i), ideal_sheaf_order (s.ideal i) x ≤ (T.mult : ℕ∞) := by
  have : CharZero T.base := hT.charZero
  intro i
  induction i with
  | zero =>
      intro _ x
      have : AlgebraicGeometry.IsOpenImmersion s.toblowup_sequence.isoZero.hom := inferInstance
      rw [s.derivation_closed_ideal_is_zero, ideal_sheaf_comap_open_immersion]
      exact add_order_eq_n_2 _
  | succ n ih =>
      intro hn x
      have hn' : n < s.toblowup_sequence.length := hn
      have ih_result_6 := ih (le_of_lt hn')
      have hno : AlgebraicGeometry.IsNoetherian (s.toblowup_sequence.blowup_sequence_term (n + 1)) :=
        tower_with_ideal_data.tower_object_noetherian generic_freeness_condition_holds hT s (n + 1) hn
      have : AlgebraicGeometry.IsLocallyNoetherian (s.toblowup_sequence.blowup_sequence_term (n + 1)) := inferInstance
      have eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth (s.composed_projection n) :=
        tower_with_ideal_data.strat_morphisms_are_smooth generic_freeness_condition_holds hT s n (le_of_lt hn')
      have h_regular_embedding_2 : locally_generated_by_chart (s.composed_projection n) (s.toblowup_sequence.center n) (s.boundary n) := by
        rw [tower_with_ideal_data.composed_projection_unfold]
        exact s.boundary_chart_satisfies_condition n hn'
      have hle : s.ideal n ≤ s.toblowup_sequence.center n ^ T.mult :=
        smooth_ideal_power_from_list (s.composed_projection n) (s.toblowup_sequence.center n) (s.ideal n)
          (s.boundary n) h_regular_embedding_2 T.mult (s.h_tower_cond n hn')
      have heq : s.ideal (n + 1) =
          integral_closure_ideal_ideal_sheaf_smooth_resolution (s.toblowup_sequence.blowup_sequence_step n) (s.toblowup_sequence.center n)
            (s.ideal n) T.mult (s.toblowup_sequence.cosimplicial_object_succ_center_commutative n hn') hle :=
        integral_closure_unique (s.toblowup_sequence.blowup_sequence_step n) (s.toblowup_sequence.center n)
          (s.ideal n) T.mult (s.toblowup_sequence.cosimplicial_object_succ_center_commutative n hn') hle
          (s.ideal (n + 1)) (s.tower_index_bound n hn')
      rw [heq]
      exact pullback_order_bound_global T.base (s.composed_projection n)
        (s.toblowup_sequence.blowup_sequence_step n) (s.toblowup_sequence.center n) (s.boundary n) h_regular_embedding_2
        (s.toblowup_sequence.cosimplicial_object_succ_center_commutative n hn') (s.ideal n) T.mult hle ih_result_6 x

end ideal_sheaf_smooth_resolution
