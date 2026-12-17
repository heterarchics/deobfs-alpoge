import Mathlib
import Background.smooth_base_change_finite_type

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

structure local_chart_data_ideal_sheaf_smooth_resolution {k : Type u} [Field k] [CharZero k] {Y V : Scheme.{u}}
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} {analytic_shift_preservation : V ⟶ Spec (CommRingCat.of k)}
    (G : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (H : smooth_closed_immersion_data k V analytic_shift_preservation) (u : V ⟶ Y) (y : ↥V) where
  func : Γ(H.ambient_affine_space, ⊤)
  mem_domain : y ∈ (H.emb ⁻¹ᵁ H.ambient_affine_space.basicOpen func)
  ambient_affine_space : Scheme.{u}
  ambient_structure_morphism : ambient_affine_space ⟶ Spec (CommRingCat.of k)
  ambient_affine : AlgebraicGeometry.IsAffine ambient_affine_space
  ambient_smooth : AlgebraicGeometry.Smooth ambient_structure_morphism
  ambient_locally_finite_type : AlgebraicGeometry.LocallyOfFiniteType ambient_structure_morphism
  h_quasi_compact_19 : AlgebraicGeometry.QuasiCompact ambient_structure_morphism
  ambient_space_morphism : ambient_affine_space ⟶ G.ambient_affine_space
  smooth_4 : AlgebraicGeometry.Smooth ambient_space_morphism
  comp_eq : ambient_space_morphism ≫ G.ambient_structure_morphism = ambient_structure_morphism
  injective_linear_preserves_rank : (H.emb ⁻¹ᵁ H.ambient_affine_space.basicOpen func).toScheme ⟶ ambient_affine_space
  derivative_inj : AlgebraicGeometry.IsClosedImmersion injective_linear_preserves_rank
  isPullback :
    CategoryTheory.IsPullback injective_linear_preserves_rank ((H.emb ⁻¹ᵁ H.ambient_affine_space.basicOpen func).ι ≫ u) ambient_space_morphism
      G.emb

namespace local_chart_data_ideal_sheaf_smooth_resolution

variable {k : Type u} [Field k] [CharZero k] {Y V : Scheme.{u}}
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} {analytic_shift_preservation : V ⟶ Spec (CommRingCat.of k)}
  {G : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma} {H : smooth_closed_immersion_data k V analytic_shift_preservation} {u : V ⟶ Y} {y : ↥V}

abbrev nonvanishing_set (C : local_chart_data_ideal_sheaf_smooth_resolution G H u y) : V.Opens :=
  H.emb ⁻¹ᵁ H.ambient_affine_space.basicOpen C.func

instance nash_blowing_up_is_affine (C : local_chart_data_ideal_sheaf_smooth_resolution G H u y) :
    AlgebraicGeometry.IsAffine C.ambient_affine_space := C.ambient_affine

instance nash_blowing_up_smooth (C : local_chart_data_ideal_sheaf_smooth_resolution G H u y) :
    AlgebraicGeometry.Smooth C.ambient_structure_morphism := C.ambient_smooth

instance nash_blowing_up_locally_finite_type (C : local_chart_data_ideal_sheaf_smooth_resolution G H u y) :
    AlgebraicGeometry.LocallyOfFiniteType C.ambient_structure_morphism :=
  C.ambient_locally_finite_type

instance nash_blowing_up_quasi_compact (C : local_chart_data_ideal_sheaf_smooth_resolution G H u y) :
    AlgebraicGeometry.QuasiCompact C.ambient_structure_morphism := C.h_quasi_compact_19

instance local_chart_morphism_smooth_instance (C : local_chart_data_ideal_sheaf_smooth_resolution G H u y) :
    AlgebraicGeometry.Smooth C.ambient_space_morphism := C.smooth_4

instance local_chart_closed_immersion_instance (C : local_chart_data_ideal_sheaf_smooth_resolution G H u y) :
    AlgebraicGeometry.IsClosedImmersion C.injective_linear_preserves_rank := C.derivative_inj

theorem local_chart_open_is_affine_open [AlgebraicGeometry.IsAffine V]
    (C : local_chart_data_ideal_sheaf_smooth_resolution G H u y) :
    AlgebraicGeometry.IsAffineOpen C.nonvanishing_set := by
  show AlgebraicGeometry.IsAffineOpen (H.emb ⁻¹ᵁ H.ambient_affine_space.basicOpen C.func)
  have h : (H.emb ⁻¹ᵁ H.ambient_affine_space.basicOpen C.func) = V.basicOpen (H.emb.app ⊤ C.func) :=
    Scheme.preimage_basicOpen H.emb C.func
  rw [h]
  exact (isAffineOpen_top V).basicOpen _

theorem local_chart_restriction_pullback (C : local_chart_data_ideal_sheaf_smooth_resolution G H u y) :
    CategoryTheory.IsPullback
      (AlgebraicGeometry.morphismRestrict H.emb (H.ambient_affine_space.basicOpen C.func))
      C.nonvanishing_set.ι (H.ambient_affine_space.basicOpen C.func).ι H.emb :=
  AlgebraicGeometry.isPullback_morphismRestrict H.emb (H.ambient_affine_space.basicOpen C.func)

end local_chart_data_ideal_sheaf_smooth_resolution

end ideal_sheaf_smooth_resolution

end
