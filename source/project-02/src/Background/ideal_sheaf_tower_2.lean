import Mathlib
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_operations
import Background.ideal_sheaf_pullback
import Background.noetherian_affine_morphisms
import Background.closed_immersion_pullback
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem ideal_sheaf_data_comap_closed_immersion
    {S S' X X' : Scheme.{u}} (i : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]
    (i' : S' ⟶ X') (p : X' ⟶ X) (q : S' ⟶ S) (hsq : i' ≫ p = q ≫ i)
    (Z : S.IdealSheafData) :
    (ideal_sheaf_data_comap p (Z.map i)).comap i' = ideal_sheaf_data_comap q Z := by
  rw [ideal_sheaf_data_comap_eq, ideal_sheaf_data_comap_eq, ← Scheme.IdealSheafData.comap_comp, hsq,
    Scheme.IdealSheafData.comap_comp, ideal_sheaf_data_map_comap_eq]

theorem ideal_sheaf_data_comap_unique
    {S S' X X' : Scheme.{u}} (i : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]
    (i' : S' ⟶ X') (p : X' ⟶ X) (q : S' ⟶ S) (hsq : i' ≫ p = q ≫ i)
    (Z : S.IdealSheafData) (h_locally_principal_4 : locally_principal_ideal (ideal_sheaf_data_comap q Z))
    (m : ℕ) (A : X.IdealSheafData) (A' : X'.IdealSheafData) (J' : S'.IdealSheafData)
    (hA : ideal_sheaf_data_comap p (Z.map i) ^ m * A' = A.comap p)
    (left_kernel_of_one_minus_eps : ideal_sheaf_data_comap q Z ^ m * J' = (A.comap i).comap q) :
    A'.comap i' = J' := by
  have h1 : (ideal_sheaf_data_comap p (Z.map i) ^ m * A').comap i' = (A.comap p).comap i' := by
    rw [hA]
  rw [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
    ideal_sheaf_data_comap_closed_immersion i i' p q hsq Z,
    ← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp] at h1
  have h2 : ideal_sheaf_data_comap q Z ^ m * A'.comap i' = ideal_sheaf_data_comap q Z ^ m * J' := by
    rw [h1, left_kernel_of_one_minus_eps]
  exact (h_locally_principal_4.pow m).ideal_sheaf_mul_cancellation_eq h2

namespace ideal_sheaf_boundary_tower

variable (hres : existence_of_factorization_through_closed_immersion.{u}) (hno : noetherian_preservation_prop.{u})
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (substitute_boundary_subscheme T j hj I₀ E₀).tower_data_type)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)

theorem tower_map_commute_succ (t : ℕ) :
    boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
        (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t =
      s.blowup_sequence_step t ≫ boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t :=
  lifted_filtration_commutes (T.boundary.get ⟨j, hj⟩).subschemeι
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr t

instance tower_morphism_is_closed_immersion (t : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) :=
  lifted_filtration_embedding_closed (T.boundary.get ⟨j, hj⟩).subschemeι
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr t

theorem tower_zero_morphism_eq_subscheme_inclusion :
    boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr 0 =
      s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι :=
  lifted_filtration_zero_morphism (T.boundary.get ⟨j, hj⟩).subschemeι
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr

private theorem tower_iso_zero_is_identity :
    (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (lifted_filtration_iso_zero_refl (T.boundary.get ⟨j, hj⟩).subschemeι
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr)

theorem tower_ideal_comap_eq_target (t : ℕ) (ht : t ≤ s.length)
    (gauss_valuation_on_polynomials : ∀ i < t, ∃ B : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      ideal_sheaf_data_comap ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map i)
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult i).comap
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map i))) :
    ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t).comap
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t := by
  revert ht gauss_valuation_on_polynomials
  induction t with
  | zero =>
    intro ht gauss_valuation_on_polynomials
    have e1 : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult 0).comap
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr 0) =
          I₀.comap (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr 0 ≫
            (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).isoZero.hom) := by
      rw [scheme_tower.iterated_ideal_base_case]
      exact (Scheme.IdealSheafData.comap_comp ..).symm
    have e2 : boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr 0 ≫
        (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).isoZero.hom =
          s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
      rw [tower_iso_zero_is_identity hres hno T j hj I₀ E₀ s hpr,
        tower_zero_morphism_eq_subscheme_inclusion hres hno T j hj I₀ E₀ s hpr]
      exact Category.comp_id _
    have eval_one_neg_three_sum_twelve : s.ideal 0 =
        I₀.comap (s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :=
      s.derivation_closed_ideal_is_zero.trans (Scheme.IdealSheafData.comap_comp ..).symm
    exact e1.trans ((congrArg (fun f => I₀.comap f) e2).trans eval_one_neg_three_sum_twelve.symm)
  | succ t IH =>
    intro ht gauss_valuation_on_polynomials
    have height_one_spectrum_of_maximal : t < s.length := ht
    have h_bounded_growth_3 : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t).comap
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
      IH (Nat.le_of_succ_le ht) (fun i hi => gauss_valuation_on_polynomials i (Nat.lt_succ_of_lt hi))
    have h0 := scheme_tower.iterated_ideal_divisibility (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr) I₀ T.mult t
      (gauss_valuation_on_polynomials t (Nat.lt_succ_self t))
    rw [boundary_subscheme_center_identity hres hno T j hj I₀ E₀ s hpr t] at h0
    have left_kernel_of_one_minus_eps : ideal_sheaf_data_comap (s.blowup_sequence_step t) (s.center t) ^ T.mult * s.ideal (t + 1) =
        (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t).comap
          (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t)).comap (s.blowup_sequence_step t) := by
      rw [h_bounded_growth_3]
      exact s.tower_index_bound t height_one_spectrum_of_maximal
    exact ideal_sheaf_data_comap_unique
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t)
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (t + 1))
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t) (s.blowup_sequence_step t)
      (tower_map_commute_succ hres hno T j hj I₀ E₀ s hpr t) (s.center t)
      (invertible_pullback (s.cosimplicial_object_succ_center_commutative t height_one_spectrum_of_maximal)) T.mult
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult (t + 1))
      (s.ideal (t + 1)) h0 left_kernel_of_one_minus_eps

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
