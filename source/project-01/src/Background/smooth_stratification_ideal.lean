import Mathlib
import Background.smooth_composition_preserved
import Background.ideal_sheaf_operations
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_support_7
import Background.ideal_order_pullback_bound
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.scheme_tower_projection
import Background.iterated_ideal_sheaf
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

private theorem smooth_implies_locally_noetherian (k : Type u) [Field k]
    {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q] :
    IsLocallyNoetherian Y :=
  AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian q

theorem smooth_stratification_preserves_smoothness_and_ideal_bound (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : scheme_tower X)
    (hd : d.tower_conditions p I m E) (hI : ∀ x : ↥X, ideal_sheaf_order I x ≤ (m : ℕ∞))
    (t : ℕ) (ht : t ≤ d.length) :
    AlgebraicGeometry.Smooth (d.proj t ≫ p) ∧
      ∀ x : ↥(d.obj t), ideal_sheaf_order (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m t) x ≤ (m : ℕ∞) := by
  revert ht
  induction t with
  | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · rw [scheme_tower.proj_zero_2]
        infer_instance
      · intro x
        rw [scheme_tower.iterated_ideal_base_case, ideal_sheaf_comap_open_immersion]
        exact hI _
  | succ s ih =>
      intro hs
      have hs' : s < d.length := hs
      obtain ⟨h_ih_result_2, ih_remainder⟩ := ih (le_of_lt hs')
      have : AlgebraicGeometry.Smooth (d.proj s ≫ p) := h_ih_result_2
      have hπ : normalized_blowup (d.map s) (d.center s) := d.blowup_map s hs'
      have h_regular_embedding_2 : locally_generated_by_chart (d.proj s ≫ p) (d.center s) (d.iterated_boundary_list E s) := hd.boundary_chart_satisfies_condition s hs'
      have h_smooth_cover_2 : AlgebraicGeometry.Smooth (d.proj (s + 1) ≫ p) := by
        rw [scheme_tower.proj_succ, Category.assoc]
        exact smooth_preserved_under_composition_with_condition h_regular_embedding_2 hπ
      refine ⟨h_smooth_cover_2, ?_⟩
      have : AlgebraicGeometry.Smooth (d.proj (s + 1) ≫ p) := h_smooth_cover_2
      have : IsLocallyNoetherian (d.obj (s + 1)) :=
        smooth_implies_locally_noetherian k (d.proj (s + 1) ≫ p)
      have h_choose_witness_3 : d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m s ≤ (d.center s) ^ m :=
        smooth_ideal_power_from_list (d.proj s ≫ p) (d.center s) (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m s) (d.iterated_boundary_list E s)
          h_regular_embedding_2 m (hd.h_tower_cond s hs')
      have q_exists : d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m (s + 1)
          = integral_closure_ideal_ideal_sheaf_smooth_resolution (d.map s) (d.center s) (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m s) m hπ h_choose_witness_3 :=
        integral_closure_unique (d.map s) (d.center s) (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m s) m hπ h_choose_witness_3
          (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m (s + 1)) (d.iterated_ideal_divisibility I m s (hd.exists_mth_root_in_idele_group s hs'))
      intro x
      rw [q_exists]
      exact pullback_order_bound_global k (d.proj s ≫ p) (d.map s) (d.center s)
        (d.iterated_boundary_list E s) h_regular_embedding_2 hπ (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m s) m h_choose_witness_3 ih_remainder x

theorem stratum_ideal_bound (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : scheme_tower X)
    (hd : d.tower_conditions p I m E) (hI : ∀ x : ↥X, ideal_sheaf_order I x ≤ (m : ℕ∞))
    (t : ℕ) (ht : t ≤ d.length) (x : ↥(d.obj t)) :
    ideal_sheaf_order (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m t) x ≤ (m : ℕ∞) :=
  (smooth_stratification_preserves_smoothness_and_ideal_bound k p I m E d hd hI t ht).2 x

end ideal_sheaf_smooth_resolution
