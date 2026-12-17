import Mathlib
import Background.flat_ideal_sheaf_pullback
import Background.etale_presheaf_compat
import Background.flat_generalizing_map
import Background.closed_immersion_pullback
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace torsion_data

theorem smooth_pullback_preserves_property (T : torsion_data.{u}) (hV : T.good_hypotheses) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q]
    (hq : h ≫ T.stratum_inclusion = q) :
    (T.pullback_structure Y q h).good_hypotheses := by
  have := hV.charZero
  have := hV.smooth
  have := hV.locally_finite_type_13
  have hqc : AlgebraicGeometry.QuasiCompact q := inferInstance
  subst hq
  have : AlgebraicGeometry.Smooth (h ≫ T.stratum_inclusion) := inferInstance
  have : AlgebraicGeometry.Flat h := inferInstance
  refine ⟨hV.charZero, ?_, ?_, hV.one_le_mult, hqc, ?_, ?_⟩
  · show AlgebraicGeometry.LocallyOfFiniteType (h ≫ T.stratum_inclusion)
    infer_instance
  · exact hV.generic_preservation_2.flat_preserves_gen_generic h
  · show AlgebraicGeometry.Smooth (h ≫ T.stratum_inclusion)
    infer_instance
  · exact smooth_pullback_ideal_sheaf_list T.stratum_inclusion h T.boundary hV.tale_covering_3

end torsion_data

end ideal_sheaf_smooth_resolution
