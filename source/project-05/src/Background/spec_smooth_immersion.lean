import Mathlib
import Background.mv_poly_reindex_equiv
import Background.jacobian_submersive_presentation

universe u

namespace ideal_sheaf_smooth_resolution

open CategoryTheory AlgebraicGeometry

variable {R : Type u} [CommRing R] {σ τ : Type u} [Fintype τ] [DecidableEq τ]

theorem spec_map_smooth [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (boolean_component_weight : Function.Injective v) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  have : Algebra.IsStandardSmooth (MvPolynomial τ R) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v) :=
    is_standard_smooth_via_localization f v boolean_component_weight
  show @Algebra.Smooth _ _ _ _ (algebraMap (MvPolynomial τ R) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)).toAlgebra
  have h : (algebraMap (MvPolynomial τ R) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)).toAlgebra =
      (inferInstance : Algebra (MvPolynomial τ R) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)) :=
    Algebra.algebra_ext _ _ fun _ => rfl
  rw [h]
  refine ⟨?_, ?_⟩ <;> infer_instance

theorem spec_map_smooth_of_relative_dimension [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (boolean_component_weight : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (standard_smooth_of_relative_dim_via_injective_vars f v boolean_component_weight n hn)

theorem spec_map_is_open_immersion
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (mvpoly_reindex_type f) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)))) := by
  have : IsLocalization.Away (jacobian_determinant_element f v) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v) := inferInstance
  exact IsOpenImmersion.of_isLocalization (jacobian_determinant_element f v) ..

instance spec_map_is_open_immersion_instance
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (mvpoly_reindex_type f) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)))) :=
  spec_map_is_open_immersion f v

theorem range_base_eq_basic_open
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Set.range ⇑(Spec.map
        (CommRingCat.ofHom (algebraMap (mvpoly_reindex_type f) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)))).base =
      (PrimeSpectrum.basicOpen (jacobian_determinant_element f v) : Set (PrimeSpectrum (mvpoly_reindex_type f))) := by
  have h := PrimeSpectrum.localization_away_comap_range (R := mvpoly_reindex_type f)
    (localization_away_jacobian_ideal_sheaf_smooth_resolution f v) (jacobian_determinant_element f v)
  exact h

theorem opens_range_eq_basic_open
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    (Spec.map
        (CommRingCat.ofHom (algebraMap (mvpoly_reindex_type f) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)))).opensRange =
      PrimeSpectrum.basicOpen (jacobian_determinant_element f v) := by
  apply TopologicalSpace.Opens.ext
  exact range_base_eq_basic_open f v

theorem algebra_map_factorization_ideal_sheaf_smooth_resolution
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    (algebraMap (MvPolynomial τ R) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)) =
      (algebraMap (mvpoly_reindex_type f) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)).comp
        (algebraMap (MvPolynomial τ R) (mvpoly_reindex_type f)) :=
  IsScalarTower.algebraMap_eq (MvPolynomial τ R) (mvpoly_reindex_type f) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)

theorem spec_map_factorization
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v))) =
      Spec.map (CommRingCat.ofHom (algebraMap (mvpoly_reindex_type f) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial τ R) (mvpoly_reindex_type f))) := by
  rw [algebra_map_factorization_ideal_sheaf_smooth_resolution f v, CommRingCat.ofHom_comp, Spec.map_comp]

end ideal_sheaf_smooth_resolution
