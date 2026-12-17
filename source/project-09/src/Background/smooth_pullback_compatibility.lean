import Mathlib
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.closed_immersion_pullback
import Background.pullback_torsion_data
import Background.monomial_ideal_ordering
import Background.boundary_ideal_tower_data
import Background.boundary_index_pullback
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_list_equivalence

theorem boundary_morphism_structure.flat_pullback_compatibility (h_boundary_class : boundary_theory_class.{u}) (T : torsion_data.{u})
    (hT : T.good_hypotheses) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (hT' : (T.pullback_of_structure Y k' q g).good_hypotheses)
    (add_order_eq_n : ∀ (A : T.scheme.IdealSheafData) (y : ↥Y), ideal_sheaf_order (A.comap g) y = ideal_sheaf_order A (g y)) :
    boundary_morphism_structure T Y k' q g := by
  refine ⟨?_, ?_, ?_, add_order_eq_n⟩
  · exact fun J 𝒞 h𝒞 base_result_concludes_main_package => h_boundary_class.flat_boundary_ideal_pullback T hT Y k' q g hT' J 𝒞 h𝒞 base_result_concludes_main_package
  · exact fun J => h_boundary_class.boundary_pullback_maps_to_boundary T hT Y k' q g hT' J
  · exact fun J => h_boundary_class.boundary_lift_through_flat_map T hT Y k' q g hT' J

theorem boundary_morphism_structure.smooth_pullback_property (h_boundary_class : boundary_theory_class.{u}) (T : torsion_data.{u})
    (hT : T.good_hypotheses) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth g] (_hq : g ≫ T.stratum_inclusion = q)
    (hT' : (T.pullback_structure Y q g).good_hypotheses) :
    boundary_morphism_structure T Y T.base q g := by
  have : AlgebraicGeometry.Flat g := inferInstance
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.stratum_inclusion := hT.smooth
  have complex_sign_to_zmod2 : (T.pullback_of_structure Y T.base q g).good_hypotheses := by
    rw [torsion_data.pullback_with_base_field_eq_specialized]
    exact hT'
  refine boundary_morphism_structure.flat_pullback_compatibility h_boundary_class T hT Y T.base q g complex_sign_to_zmod2 ?_
  intro A y
  exact smooth_comap_ideal_sheaf_stalk_eq T.base T.stratum_inclusion g A y

theorem smooth_pullback_ideal_compatibility_holds (h_boundary_class : boundary_theory_class.{u}) :
    smooth_pullback_ideal_compatibility.{u} := by
  refine main_theorem_from_smooth_pullback h_boundary_class ?_
  intro T hT Y q h aeval_homogeneous_scaling_span_integrality_transcendence hq hT'
  have : AlgebraicGeometry.Smooth h := aeval_homogeneous_scaling_span_integrality_transcendence
  exact boundary_morphism_structure.smooth_pullback_property h_boundary_class T hT.valid Y q h hq hT'.valid

theorem monomial_comparison_main_holds (h_boundary_class : boundary_theory_class.{u}) :
    monomial_comparison_main.{u} :=
  smooth_implies_tower_existence (smooth_pullback_ideal_compatibility_holds h_boundary_class)

end ideal_sheaf_list_equivalence

end ideal_sheaf_smooth_resolution

end
