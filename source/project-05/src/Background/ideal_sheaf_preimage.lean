import Mathlib
import Background.ideal_sheaf_jacobian_3
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.base_change_boundary
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

theorem ideal_sheaf_preimage_compatibility (T : torsion_data.{u}) (hV : T.good_hypotheses)
    (K : Type u) [Field K] (f : T.base →+* K)
    (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData) (m : ℕ) :
    ideal_sheaf_vanishing_set ((T.base_change_along_field_ext K f).set_boundary E').ideal m =
      (pullback_fst_specialization_map T K f) ⁻¹' ideal_sheaf_vanishing_set T.ideal m := by
  have : CharZero T.base := hV.charZero
  have : CharZero K := (RingHom.charZero_iff f.injective).mp hV.charZero
  have : AlgebraicGeometry.Smooth T.stratum_inclusion := hV.smooth
  exact support_comap_preimage T.stratum_inclusion (CommRingCat.ofHom f) T.ideal m

end ideal_sheaf_smooth_resolution
