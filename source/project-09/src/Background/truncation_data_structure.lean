import Mathlib
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.ideal_sheaf_compatibility
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_cover_invariants
import Background.pullback_torsion_data
import Background.boundary_ideal_tower_data
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

structure truncation_data_structure (T : torsion_data.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) where
  scheme_4 : Scheme.{u}
  scheme_2 : Scheme.{u}
  index_of_positive_depth_element : scheme_4 ⟶ T.scheme
  stratum_inclusion : scheme_4 ⟶ Spec (CommRingCat.of T.base)
  ideal : scheme_4.IdealSheafData
  mult : ℕ
  boundary : List scheme_4.IdealSheafData
  left : scheme_2 ⟶ scheme_4
  top : scheme_2 ⟶ Y
  witt_ghost_comp_bound : index_of_positive_depth_element ≫ T.stratum_inclusion = stratum_inclusion
  dim_le : scheme_dim scheme_4 ≤ T.dim
  isPullback : IsPullback left top index_of_positive_depth_element g
  valid : (torsion_data.mk T.base scheme_4 stratum_inclusion ideal mult boundary).good_hypotheses

namespace truncation_data_structure

variable {T : torsion_data.{u}} {Y : Scheme.{u}} {g : Y ⟶ T.scheme}

abbrev pullback_data_along_divisor (S : truncation_data_structure T g) : torsion_data.{u} :=
  torsion_data.mk T.base S.scheme_4 S.stratum_inclusion S.ideal S.mult S.boundary

abbrev truncation_with_field_extension (S : truncation_data_structure T g) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (E : List S.scheme_2.IdealSheafData) :
    torsion_data.{u} :=
  (S.pullback_data_along_divisor.pullback_of_structure S.scheme_2 k' (S.top ≫ q) S.left).set_boundary E

theorem ideal_comap_evaluation (S : truncation_data_structure T g) (hT : T.good_hypotheses)
    (hg : ideal_sheaf_comap_base_compatible T g) (A : S.scheme_4.IdealSheafData) (y : ↥S.scheme_2) :
    ideal_sheaf_order (A.comap S.left) y = ideal_sheaf_order A (S.left.base y) := by
  have complex_sign_to_zmod2 :
      (torsion_data.mk T.base S.scheme_4 S.stratum_inclusion S.ideal T.mult S.boundary).good_hypotheses :=
    { charZero := S.valid.charZero
      locally_finite_type_13 := S.valid.locally_finite_type_13
      generic_preservation_2 := S.valid.generic_preservation_2
      one_le_mult := hT.one_le_mult
      quasi_compact_hyp := S.valid.quasi_compact_hyp
      smooth := S.valid.smooth
      tale_covering_3 := S.valid.tale_covering_3 }
  exact hg S.scheme_4 S.index_of_positive_depth_element S.stratum_inclusion S.ideal S.boundary complex_sign_to_zmod2 S.witt_ghost_comp_bound
    S.scheme_2 S.left S.top S.isPullback A y

theorem ideal_comap_bound_preserved (S : truncation_data_structure T g) (hT : T.good_hypotheses)
    (hg : ideal_sheaf_comap_base_compatible T g) (A : S.scheme_4.IdealSheafData) (c : ℕ∞)
    (hA : ∀ x : ↥S.scheme_4, ideal_sheaf_order A x ≤ c) (y : ↥S.scheme_2) :
    ideal_sheaf_order (A.comap S.left) y ≤ c := by
  rw [S.ideal_comap_evaluation hT hg A y]
  exact hA (S.left.base y)

theorem flatness_of_left_morphism (S : truncation_data_structure T g) [AlgebraicGeometry.Flat g] :
    AlgebraicGeometry.Flat S.left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) S.isPullback.flip ‹AlgebraicGeometry.Flat g›

end truncation_data_structure

def boundary_comap_compatibility (T : torsion_data.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : truncation_data_structure T g) (E : List S.scheme_2.IdealSheafData),
    torsion_data.equivalent_non_top (List.map (fun D => D.comap S.left) S.boundary) E →
    (S.truncation_with_field_extension k' q E).good_hypotheses →
      decomposition_second_component E (S.ideal.comap S.left)
        = (decomposition_second_component S.boundary S.ideal).comap S.left

def functorial_smoothness_condition (F : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (n : ℕ) (T : torsion_data.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : truncation_data_structure T g),
    (∀ x : ↥S.scheme_4, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞)) →
    ∀ (E : List S.scheme_2.IdealSheafData),
      torsion_data.equivalent_non_top (List.map (fun D => D.comap S.left) S.boundary) E →
      (S.truncation_with_field_extension k' q E).good_hypotheses →
      scheme_dim S.scheme_2 ≤ n →
        stratification_lift S.left (F (S.truncation_with_field_extension k' q E)).toblowup_sequence (F S.pullback_data_along_divisor).toblowup_sequence

def trivialization_smoothness_condition (τ : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : truncation_data_structure T g),
    ideal_sheaf_list_equivalence.valid_triple S.pullback_data_along_divisor →
    ∀ (E : List S.scheme_2.IdealSheafData),
      torsion_data.equivalent_non_top (List.map (fun D => D.comap S.left) S.boundary) E →
      ideal_sheaf_list_equivalence.valid_triple (S.truncation_with_field_extension k' q E) →
        stratification_lift S.left
          (resolve_structure_from_data τ (S.truncation_with_field_extension k' q E)).toblowup_sequence
          (resolve_structure_from_data τ S.pullback_data_along_divisor).toblowup_sequence

structure smoothness_data_bundle (τ : ideal_sheaf_data_compat_class.{u}) (F : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (n : ℕ)
    (T : torsion_data.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) : Prop where
  rule : functorial_smoothness_condition F n T g k' q
  flat : AlgebraicGeometry.Flat g
  smoothness_condition_2 : trivialization_smoothness_condition τ T g k' q
  boundary_compat : boundary_comap_compatibility T g k' q
  order : ideal_sheaf_comap_base_compatible T g

end ideal_sheaf_smooth_resolution

end
