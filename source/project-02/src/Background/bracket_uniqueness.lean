import Mathlib
import Background.pushforward_ideal_filtration
import Background.smooth_invariant_properties
import Background.pullback_flat_equivalence
import Background.scheme_open_cover_reduced
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem bracket_uniqueness (R : smooth_invariant_family_universe.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      (B B' : blowup_sequence Y),
      smooth_invariant_etale_local R k Y p B → smooth_invariant_etale_local R k Y p B' → B.filtration_isomorphic B' := by
  intro k hk transition_matrix_existence Y p hft hqc h_main_bound_4 B B' hB hB'
  obtain ⟨W, q, g, h_periodic_affine, h_nonvanishing_frame, h_obtain_4, h_coeff_zero_eq_2, jacobian_nondegenerate, h_comp_bound_2, hcomp⟩ :=
    exists_etale_affine_smooth_cover Y p
  have : AlgebraicGeometry.IsAffine W := h_periodic_affine
  have : AlgebraicGeometry.IsReduced W := h_nonvanishing_frame
  have : AlgebraicGeometry.LocallyOfFiniteType q := h_obtain_4
  have : AlgebraicGeometry.QuasiCompact q := h_coeff_zero_eq_2
  have : AlgebraicGeometry.Etale g := jacobian_nondegenerate
  have : AlgebraicGeometry.Surjective g := h_comp_bound_2
  have : AlgebraicGeometry.Flat g := inferInstance
  have hs : ∀ y : ↥Y, ∃ w : ↥W, g.base w = y := fun y => h_comp_bound_2.surj y
  exact (hB W q g hcomp hs).derivation_transfer (hB' W q g hcomp hs) (blowup_sequence.filtration_isomorphic_to_self _)

end ideal_sheaf_smooth_resolution

end
