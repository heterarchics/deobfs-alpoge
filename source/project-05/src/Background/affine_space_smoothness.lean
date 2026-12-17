import Mathlib
import Background.affine_space_coordinates
import Background.smooth_invariant_properties

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

private theorem mv_polynomial_is_smooth (k : Type u) [Field k] (n : ℕ) :
    Algebra.Smooth k (MvPolynomial (ULift.{u} (Fin n)) k) :=
  ⟨inferInstance, inferInstance⟩

private theorem algebra_map_multivariate_polynomial_smooth (k : Type u) [Field k] (n : ℕ) :
    RingHom.Smooth (algebraMap k (MvPolynomial (ULift.{u} (Fin n)) k)) :=
  RingHom.smooth_algebraMap.mpr (mv_polynomial_is_smooth k n)

private theorem spec_iso_inv_comp_eq_spec_map_C (k : Type u) [Field k] (n : ℕ) :
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of k)).inv ≫
        affine_space_projection k (ULift.{u} (Fin n)) =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin n)) k)) :=
  AffineSpace.SpecIso_inv_over _

private theorem eq_spec_iso_hom_comp_spec_map_C (k : Type u) [Field k] (n : ℕ) :
    affine_space_projection k (ULift.{u} (Fin n)) =
      (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of k)).hom ≫
        Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin n)) k)) := by
  rw [← spec_iso_inv_comp_eq_spec_map_C k n, Iso.hom_inv_id_assoc]

theorem affine_space_smoothness : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u} := by
  intro k _ n
  have hC : AlgebraicGeometry.Smooth
      (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin n)) k))) :=
    (AlgebraicGeometry.HasRingHomProperty.Spec_iff
      (P := @AlgebraicGeometry.Smooth)).mpr (algebra_map_multivariate_polynomial_smooth k n)
  rw [eq_spec_iso_hom_comp_spec_map_C k n]
  infer_instance

theorem affine_space_smooth_covering_property : affine_space_smooth_property.{u} := by
  intro k _ n
  refine ⟨by simp, fun x => ⟨⊤, trivial, n,
    ⟨(⊤ : (affine_space k (ULift.{u} (Fin n))).Opens).ι, rfl, ?_⟩,
    fun _ => none, by simp, by simp, by simp⟩⟩
  infer_instance

end ideal_sheaf_smooth_resolution
