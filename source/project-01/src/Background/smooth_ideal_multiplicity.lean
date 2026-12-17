import Mathlib
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.truncation_data_structure
import Background.boundary_pair_structure
import Background.ideal_closure_equivalence
import Background.ideal_sheaf_compatibility
import Background.pullback_torsion_data
import Background.ideal_sheaf_local_span
import Background.flat_morphism_tower
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace truncation_data_structure

variable {T : torsion_data.{u}} {Y : Scheme.{u}} {g : Y ⟶ T.scheme}

theorem smooth_of_smooth_morphism (S : truncation_data_structure T g) [AlgebraicGeometry.Smooth g] :
    AlgebraicGeometry.Smooth S.left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) S.isPullback.flip ‹AlgebraicGeometry.Smooth g›

theorem left_top_commutes_with_q (S : truncation_data_structure T g) (q : Y ⟶ Spec (CommRingCat.of T.base))
    (hq : g ≫ T.stratum_inclusion = q) :
    S.left ≫ S.stratum_inclusion = S.top ≫ q := by
  rw [← S.witt_ghost_comp_bound, ← hq, ← Category.assoc, S.isPullback.w, Category.assoc]

theorem transfer_smooth_truncation_multiplicity (h_boundary_class : boundary_theory_class.{u}) (S : truncation_data_structure T g)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (E : List S.scheme_2.IdealSheafData)
    (hE : torsion_data.equivalent_non_top (List.map (fun D => D.comap S.left) S.boundary) E)
    (hV : (S.truncation_with_field_extension k' q E).good_hypotheses) :
    (S.pullback_data_along_divisor.pullback_of_structure S.scheme_2 k' (S.top ≫ q) S.left).good_hypotheses :=
  h_boundary_class.boundary_theory_main (S.truncation_with_field_extension k' q E) hV
    ((S.pullback_data_along_divisor.pullback_of_structure S.scheme_2 k' (S.top ≫ q) S.left).boundary) hE.symm

theorem ideal_comap_multiplicity_bound (S : truncation_data_structure T g) (hT : T.good_hypotheses)
    (hg : ideal_sheaf_comap_base_compatible T g)
    (add_order_eq_n_2 : ∀ x : ↥S.scheme_4, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞)) (y : ↥S.scheme_2) :
    ideal_sheaf_order (S.ideal.comap S.left) y ≤ (S.mult : ℕ∞) :=
  S.ideal_comap_bound_preserved hT hg S.ideal _ add_order_eq_n_2 y

end truncation_data_structure

theorem main_result_ideal_sheaf_smooth_resolution_3 (hG : boundary_pair_structure.{u}) (τ : ideal_sheaf_data_compat_class.{u}) (n : ℕ)
    (F h_ideal_sheaf_2 : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hF : full_inductive_property (fun d => d ≤ n) F h_ideal_sheaf_2)
    (T : torsion_data.{u}) (hT : T.good_hypotheses) (hdim : T.dim ≤ n) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g]
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (hq : g ≫ T.stratum_inclusion = q) :
    smoothness_data_bundle τ F n T g T.base q := by
  have comap_base_compat : ideal_sheaf_comap_base_compatible T g := smooth_morphism_satisfies_comap_compat T hT g
  refine ⟨?_, ?_, ?_, ?_, comap_base_compat⟩
  · intro S add_order_eq_n_2 E hE hV h_dim_eq_sd
    have : AlgebraicGeometry.Smooth S.left := truncation_data_structure.smooth_of_smooth_morphism S
    exact hF.inductive_step_bound S.pullback_data_along_divisor S.valid (le_trans S.dim_le hdim) add_order_eq_n_2 S.scheme_2
      (S.top ≫ q) S.left (truncation_data_structure.left_top_commutes_with_q S q hq) E hE hV h_dim_eq_sd
      (fun y => truncation_data_structure.ideal_comap_multiplicity_bound S hT comap_base_compat add_order_eq_n_2 y)
  · exact inferInstance
  · intro S h_nat_degree_bound_3 E hE monic_preserved
    have : AlgebraicGeometry.Smooth S.left := truncation_data_structure.smooth_of_smooth_morphism S
    exact smooth_tangential_constructibility hG.boundary_theory_cls τ S.pullback_data_along_divisor h_nat_degree_bound_3
      S.scheme_2 (S.top ≫ q) S.left (truncation_data_structure.left_top_commutes_with_q S q hq) E hE monic_preserved
  · intro S E hE hV
    have : AlgebraicGeometry.Smooth S.left := truncation_data_structure.smooth_of_smooth_morphism S
    exact hG.ideal_extended_boundary_comap_smooth S.pullback_data_along_divisor S.valid S.scheme_2
      (S.top ≫ q) S.left (truncation_data_structure.left_top_commutes_with_q S q hq)
      (truncation_data_structure.transfer_smooth_truncation_multiplicity hG.boundary_theory_cls S T.base q E hE hV)
      E hE hV

end ideal_sheaf_smooth_resolution

end
