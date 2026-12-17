import Mathlib
import Background.mv_poly_reindex_equiv

universe u

namespace ideal_sheaf_smooth_resolution

variable {R : Type u} [CommRing R] {σ τ : Type u}

noncomputable section

abbrev jacobian_determinant_element [Fintype τ] [DecidableEq τ] (f : τ → MvPolynomial σ R) (v : τ → σ) :
    mvpoly_reindex_type f :=
  mvpoly_reindex_alg_equiv f (pderiv_matrix f v).det

abbrev localization_away_jacobian_ideal_sheaf_smooth_resolution [Fintype τ] [DecidableEq τ] (f : τ → MvPolynomial σ R) (v : τ → σ) : Type u :=
  Localization.Away (jacobian_determinant_element f v)

theorem jacobian_is_unit_in_localization [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    IsUnit (algebraMap (mvpoly_reindex_type f) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v) (jacobian_determinant_element f v)) :=
  IsLocalization.map_units (M := Submonoid.powers (jacobian_determinant_element f v)) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)
    ⟨jacobian_determinant_element f v, Submonoid.mem_powers _⟩

theorem jacobian_matrix_is_unit_in_localization [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (boolean_component_weight : Function.Injective v) :
    IsUnit (algebraMap (mvpoly_reindex_type f) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)
      (pre_submersive_presentation_ideal_sheaf_smooth_resolution f v boolean_component_weight).jacobian) := by
  rw [jacobian_eq_sign_times_det_pderiv, map_mul, map_pow, map_neg, map_one]
  exact ((isUnit_one.neg).pow _).mul (jacobian_is_unit_in_localization f v)

private def submersive_presentation_via_localization [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) :
    Algebra.SubmersivePresentation (mvpoly_reindex_type f) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v) Unit Unit :=
  Algebra.SubmersivePresentation.localizationAway (S := localization_away_jacobian_ideal_sheaf_smooth_resolution f v) (r := jacobian_determinant_element f v)

private def pre_submersive_presentation_comp [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (boolean_component_weight : Function.Injective v) :
    Algebra.PreSubmersivePresentation (MvPolynomial τ R) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v) (Unit ⊕ σ) (Unit ⊕ τ) :=
  Algebra.PreSubmersivePresentation.comp (submersive_presentation_via_localization f v).toPreSubmersivePresentation
    (pre_submersive_presentation_ideal_sheaf_smooth_resolution f v boolean_component_weight)

private theorem pre_submersive_jacobian_is_unit [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (boolean_component_weight : Function.Injective v) :
    IsUnit (pre_submersive_presentation_comp f v boolean_component_weight).jacobian := by
  rw [pre_submersive_presentation_comp,
    Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    Algebra.smul_def]
  exact (jacobian_matrix_is_unit_in_localization f v boolean_component_weight).mul (submersive_presentation_via_localization f v).jacobian_isUnit

private def submersive_presentation_reindexed [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (boolean_component_weight : Function.Injective v) :
    Algebra.SubmersivePresentation (MvPolynomial τ R) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)
      (Unit ⊕ Fin (Fintype.card σ)) (Unit ⊕ Fin (Fintype.card τ)) :=
  Algebra.SubmersivePresentation.reindex
    { toPreSubmersivePresentation := pre_submersive_presentation_comp f v boolean_component_weight
      jacobian_isUnit := pre_submersive_jacobian_is_unit f v boolean_component_weight }
    (Equiv.sumCongr (Equiv.refl Unit) (Fintype.equivFin σ).symm)
    (Equiv.sumCongr (Equiv.refl Unit) (Fintype.equivFin τ).symm)

theorem is_standard_smooth_via_localization [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (boolean_component_weight : Function.Injective v) :
    Algebra.IsStandardSmooth (MvPolynomial τ R) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v) := by
  constructor
  exact ⟨Unit ⊕ Fin (Fintype.card σ), Unit ⊕ Fin (Fintype.card τ), inferInstance, inferInstance,
    ⟨submersive_presentation_reindexed f v boolean_component_weight⟩⟩

theorem is_standard_smooth_of_relative_dimension [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (boolean_component_weight : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    Algebra.IsStandardSmoothOfRelativeDimension n (MvPolynomial τ R) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v) := by
  constructor
  refine ⟨Unit ⊕ Fin (Fintype.card σ), Unit ⊕ Fin (Fintype.card τ), inferInstance, inferInstance,
    submersive_presentation_reindexed f v boolean_component_weight, ?_⟩
  rw [Nat.card_eq_fintype_card (α := σ), Nat.card_eq_fintype_card (α := τ)] at hn
  have h1 : Nat.card (Unit ⊕ Fin (Fintype.card σ)) = 1 + Fintype.card σ := by
    rw [Nat.card_sum]
    simp
  have h2 : Nat.card (Unit ⊕ Fin (Fintype.card τ)) = 1 + Fintype.card τ := by
    rw [Nat.card_sum]
    simp
  show Nat.card (Unit ⊕ Fin (Fintype.card σ)) - Nat.card (Unit ⊕ Fin (Fintype.card τ)) = n
  rw [h1, h2]
  omega

theorem algebra_map_is_standard_smooth [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (boolean_component_weight : Function.Injective v) :
    RingHom.IsStandardSmooth (algebraMap (MvPolynomial τ R) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)) := by
  have h : RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v))
      = (inferInstance : Algebra (MvPolynomial τ R) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)) :=
    Algebra.algebra_ext _ _ (fun r => rfl)
  show @Algebra.IsStandardSmooth _ _ _ _
    (RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)))
  rw [h]
  exact is_standard_smooth_via_localization f v boolean_component_weight

theorem standard_smooth_of_relative_dim_via_injective_vars
    [Fintype τ] [DecidableEq τ] [Fintype σ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (boolean_component_weight : Function.Injective v) (n : ℕ)
    (hn : Nat.card σ = n + Nat.card τ) :
    RingHom.IsStandardSmoothOfRelativeDimension n
      (algebraMap (MvPolynomial τ R) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)) := by
  have h : RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v))
      = (inferInstance : Algebra (MvPolynomial τ R) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)) :=
    Algebra.algebra_ext _ _ (fun r => rfl)
  show @Algebra.IsStandardSmoothOfRelativeDimension n _ _ _ _
    (RingHom.toAlgebra (algebraMap (MvPolynomial τ R) (localization_away_jacobian_ideal_sheaf_smooth_resolution f v)))
  rw [h]
  exact is_standard_smooth_of_relative_dimension f v boolean_component_weight n hn

end

end ideal_sheaf_smooth_resolution
