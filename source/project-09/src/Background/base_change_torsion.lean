import Mathlib
import Background.affine_smooth_pullback
import Background.flat_generalizing_map
import Background.closed_immersion_pullback
import Background.ideal_sheaf_construction
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace torsion_data

theorem good_hypotheses_preserved_under_base_change (T : torsion_data.{u}) (hV : T.good_hypotheses) (L : Type u) [Field L]
    [CharZero L] (f : T.base →+* L) : (T.base_change_along_field_ext L f).good_hypotheses := by
  have := hV.smooth
  have := hV.locally_finite_type_13
  have := hV.quasi_compact_hyp
  have homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat (spec_map_of_field_hom T.base L f) :=
    spec_map_field_hom_flat T.base L f
  have hfst : AlgebraicGeometry.Flat (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) :=
    inferInstance
  refine
    { charZero := ‹CharZero L›
      locally_finite_type_13 := ?_
      generic_preservation_2 := ?_
      one_le_mult := hV.one_le_mult
      quasi_compact_hyp := ?_
      smooth := ?_
      tale_covering_3 := ?_ }
  · exact
      (inferInstance : AlgebraicGeometry.LocallyOfFiniteType
        (pullback.snd T.stratum_inclusion (spec_map_of_field_hom T.base L f)))
  · exact hV.generic_preservation_2.flat_preserves_gen_generic
      (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
  · exact
      (inferInstance : AlgebraicGeometry.QuasiCompact
        (pullback.snd T.stratum_inclusion (spec_map_of_field_hom T.base L f)))
  · exact smooth_base_change_ideal_sheaf_smooth_resolution T.stratum_inclusion (CommRingCat.ofHom f)
  · exact base_change_preserves_smoothness_list T.stratum_inclusion (CommRingCat.ofHom f) T.boundary hV.tale_covering_3

end torsion_data

end ideal_sheaf_smooth_resolution
