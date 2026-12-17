import Mathlib
import Background.scheme_ideal_coprod
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.smooth_ideal_sheaf_multiplicity
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_pullback_3
import Background.resolution_singularity_inductive
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

namespace blowup_boundary_convergence

theorem smooth_tower_empty_fiber_result
    (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (T : torsion_data.{u}) (h : valid_induction_hypothesis P T)
    (Y : Scheme.{u}) (φ : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth φ]
    (n : blowup_sequence Y) (hn : n.length = 0)
    (hempty : ideal_sheaf_vanishing_set (T.ideal.comap φ) T.mult = (∅ : Set ↥Y)) :
    stratification_lift φ n (apply_inverse_to_family hinv A T).toblowup_sequence := by
  have : CharZero T.base := h.valid.charZero
  have : AlgebraicGeometry.Smooth T.stratum_inclusion := h.valid.smooth
  refine trivial_source_cover_lift φ n
    (apply_inverse_to_family hinv A T).toblowup_sequence hn ?_
  intro i hi ψ hψ
  refine comap_top_of_disjoint_support ψ ((apply_inverse_to_family hinv A T).toblowup_sequence.center i) ?_
  intro y hy
  have hmem : ((apply_inverse_to_family hinv A T).toblowup_sequence.stratum_inclusion i).base (ψ.base y)
      ∈ ideal_sheaf_vanishing_set T.ideal T.mult :=
    smooth_ideal_main_results.ideal_membership_from_center_support T h.valid (apply_inverse_to_family hinv A T) i hi
      (ψ.base y) hy
  have hfy : φ.base y ∈ ideal_sheaf_vanishing_set T.ideal T.mult := by
    have h1 : φ.base y
        = ((apply_inverse_to_family hinv A T).toblowup_sequence.stratum_inclusion i).base (ψ.base y) := by
      rw [← hψ]
      rfl
    rw [h1]
    exact hmem
  have hcs := smooth_comap_ideal_sheaf_sing_locus_pullback T.base T.stratum_inclusion φ T.ideal T.mult
  rw [hempty] at hcs
  have hy2 : y ∈ (∅ : Set ↥Y) := by
    rw [hcs]
    exact hfy
  exact hy2.elim

theorem smooth_tower_empty_fiber_with_extra
    (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (h_resolution_hyp : inductive_hypothesis_for_resolution hinv P A) (h_resolution_stmt : resolution_inductive_statement hinv P A B)
    (T : torsion_data.{u}) (h : valid_induction_hypothesis P T)
    (Y : Scheme.{u}) (φ : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth φ]
    (n : blowup_sequence Y) (hn : n.length = 0)
    (hempty : ideal_sheaf_vanishing_set (T.ideal.comap φ) T.mult = (∅ : Set ↥Y)) :
    stratification_lift φ n (apply_inverse_to_family hinv A T).toblowup_sequence :=
  smooth_tower_empty_fiber_result hinv P A T h Y φ n hn hempty

end blowup_boundary_convergence

end ideal_sheaf_smooth_resolution
