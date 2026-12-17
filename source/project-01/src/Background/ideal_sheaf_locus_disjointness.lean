import Mathlib
import Background.blowup_factorization
import Background.ideal_sheaf_comap_support
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.closed_immersion_pullback
import Background.ideal_sheaf_tower_2
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.boundary_resolution
import Background.ideal_sheaf_smooth_tower
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_boundary_tower

theorem comap_empty_implies_disjoint_support
    {S X : Scheme.{u}} (ι : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion ι]
    (J : X.IdealSheafData) (m : ℕ) (h : ideal_sheaf_vanishing_set (J.comap ι) m = ∅) :
    ideal_sheaf_vanishing_set J m ∩ (↑(Scheme.Hom.ker ι).support : Set ↥X) = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx existence_of_differentiable_determinant_function
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed (Set.range ⇑ι.base) :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding ι).isClosed_range
  have hx1 : x ∈ closure (Set.range ⇑ι.base) := by
    rw [Scheme.Hom.support_ker ι] at existence_of_differentiable_determinant_function
    exact existence_of_differentiable_determinant_function
  rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.closure_eq] at hx1
  obtain ⟨y, hy⟩ := hx1
  have hxo : (m : ℕ∞) ≤ ideal_sheaf_order J x := hx
  have h3 : (m : ℕ∞) ≤ ideal_sheaf_order (J.comap ι) y := by
    refine le_trans ?_ (comap_ideal_sheaf_stalk_le ι J y)
    rw [hy]
    exact hxo
  have h4 : y ∈ ideal_sheaf_vanishing_set (J.comap ι) m := h3
  rw [h] at h4
  exact h4

theorem locus_disjoint_kernel_support_inductive
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hno : noetherian_preservation_prop.{u})
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (s : (boundary_step_default T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (log_height_division_bound : ∀ i < s.length,
      ∃ B : ((boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).obj
          (i + 1)).IdealSheafData,
        ideal_sheaf_data_comap
            ((boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).map i)
            ((boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).center i) ^ T.mult *
            B =
          (((boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
              (ideal_comap_identity T) T.mult i).comap
            ((boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).map i)))
    (hempty : ideal_sheaf_vanishing_set (s.ideal s.length) T.mult = ∅) :
    ideal_sheaf_vanishing_set
          ((boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
            T.ideal T.mult s.length)
          T.mult ∩
        (↑(Scheme.Hom.ker
              (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr
                s.length)).support :
          Set ↥((boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).obj s.length)) =
      ∅ := by
  have fiber_product_construction : ideal_comap_identity T = T.ideal := by
    show T.ideal.comap (CategoryStruct.id T.scheme) = T.ideal
    simp
  have hcomap := tower_ideal_comap_eq_target hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T)
    s hpr s.length le_rfl log_height_division_bound
  have diagram_commutes :
      (boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
          T.ideal T.mult s.length =
        (boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
          (ideal_comap_identity T) T.mult s.length :=
    congrArg
      (fun I => (boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
        I T.mult s.length) fiber_product_construction.symm
  refine comap_empty_implies_disjoint_support
    (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr s.length) _ T.mult ?_
  rw [diagram_commutes, hcomap]
  exact hempty

theorem locus_disjoint_kernel_support_extend
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hno : noetherian_preservation_prop.{u})
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : normalized_blowup (CategoryStruct.id T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (log_height_division_bound : ∀ i < s.length,
      ∃ B : ((boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).obj
          (i + 1)).IdealSheafData,
        ideal_sheaf_data_comap
            ((boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).map i)
            ((boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).center i) ^
              T.mult * B =
          (((boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
              (restricted_ideal_at_boundary_j T j hj) T.mult i).comap
            ((boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).map i)))
    (house_one_le_one_house_function_and_theta_polynomials :
      (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
            (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
          T.ideal T.mult 1 =
        (restricted_ideal_at_boundary_j T j hj).comap
          (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).isoZero.hom)
    (hempty : ideal_sheaf_vanishing_set (s.ideal s.length) T.mult = ∅) :
    ideal_sheaf_vanishing_set
          ((scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
                (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s
                  hpr)).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
            T.ideal T.mult (s.length + 1))
          T.mult ∩
        (↑(Scheme.Hom.ker
              (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr
                s.length)).support :
          Set ↥((boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).obj
            s.length)) =
      ∅ := by
  have h1 := scheme_tower.tower_shift_comap_succ (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
    (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)
    T.ideal (restricted_ideal_at_boundary_j T j hj) T.mult house_one_le_one_house_function_and_theta_polynomials s.length
  have h2 := tower_ideal_comap_eq_target hres hno T j hj (restricted_ideal_at_boundary_j T j hj)
    (restricted_boundary_at_j T j hj) s hpr s.length le_rfl log_height_division_bound
  refine comap_empty_implies_disjoint_support
    (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr s.length)
    _ T.mult ?_
  rw [h1, h2]
  exact hempty

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution
