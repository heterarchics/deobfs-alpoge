import Mathlib
import Background.toric_affine_patch_morphism
import Background.ideal_sheaf_localization_4
import Background.affine_scheme_ideal_maps
import Background.ideal_sheaf_order_bound
import Background.stalk_ideal_germ
import Background.irreducible_topology_properties
import Background.krull_dimension_properties
import Background.krull_dim_local_bound
import Background.scheme_dim_torsion_data

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

private theorem smooth_of_closed_immersion_composition {k : Type u} [Field k] {X X' : Scheme.{u}}
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion τ] [AlgebraicGeometry.Smooth (τ ≫ p)] :
    AlgebraicGeometry.Smooth (τ.ker.subschemeι ≫ p) := by
  have key : inv τ.toImage ≫ τ = τ.ker.subschemeι :=
    (IsIso.inv_comp_eq _).mpr τ.toImage_imageι.symm
  have h2 : τ.ker.subschemeι ≫ p = inv τ.toImage ≫ (τ ≫ p) := by
    rw [← Category.assoc, key]
  rw [h2]
  infer_instance

theorem ker_le_map_ideal_sheaf {X X' : Scheme.{u}} (f : X ⟶ X') (I : X.IdealSheafData) :
    f.ker ≤ I.map f := by
  have h : (⊥ : X.IdealSheafData).map f ≤ I.map f :=
    Scheme.IdealSheafData.map_mono f bot_le
  rwa [Scheme.IdealSheafData.map_bot] at h

theorem smooth_closed_immersion_bound {k : Type u} [Field k] [CharZero k]
    {X X' : Scheme.{u}} (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (τ : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion τ]
    [AlgebraicGeometry.Smooth (τ ≫ p)]
    (existence_of_differentiable_determinant_function : gen_generic_preservation τ.ker) (I : X.IdealSheafData) (x : ↥X') :
    ideal_sheaf_order (I.map τ) x ≤ 1 := by
  refine le_trans (ideal_sheaf_order_antitone (ker_le_map_ideal_sheaf τ I) x) ?_
  by_cases hx : x ∈ τ.ker.support
  · have : AlgebraicGeometry.Smooth (τ.ker.subschemeι ≫ p) := smooth_of_closed_immersion_composition p τ
    obtain ⟨U, m, c, S, hxU, hU, hD⟩ :=
      smooth_ideal_sheaf_local_generator p τ.ker x hx
    have hD' : τ.ker.comap U.ι = c.pullback_ideal S := hD
    rcases S.eq_empty_or_nonempty with hS | ⟨j, hj⟩
    · subst hS
      exfalso
      have hypothesis_name : c.pullback_ideal (∅ : Finset (Fin m))
          = (⊥ : (affine_space_scheme k m).IdealSheafData).comap c.map := by
        rw [tale_chart_data.pullback_ideal_eq, affine_patch_empty_is_bot]
      have h_open_3 : (U : Set ↥X') ⊆ (τ.ker.support : Set ↥X') := by
        intro y hy
        have hy' : y ∈ Set.range ⇑U.ι.base := by
          rw [Scheme.Opens.range_ι]
          exact hy
        obtain ⟨z, rfl⟩ := hy'
        have h1 : z ∈ ((τ.ker.comap U.ι).support : Set ↥U.toScheme) := by
          rw [hD', hypothesis_name, comap_support_equals_preimage]
          simp [Scheme.IdealSheafData.support_bot]
        rw [comap_support_equals_preimage] at h1
        exact h1
      have h_image_in_r : irreducibleComponent x ∈ irreducibleComponents ↥X' :=
        irreducibleComponent_mem_irreducibleComponents x
      refine existence_of_differentiable_determinant_function _ h_image_in_r ?_
      have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := closure_irreducible_closed_open_intersection (isClosed_irreducibleComponent)
        (isIrreducible_irreducibleComponent) U.2 ⟨x, mem_irreducibleComponent, hxU⟩
      rw [← nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
      refine closure_minimal ?_ (τ.ker.support).2
      exact fun y hy => h_open_3 hy.2
    · exact ideal_sheaf_data_order_le_one_finset_v2 p hU c S j hj τ.ker hD x hxU
  · have h0 : ideal_sheaf_order τ.ker x = 0 := (multiplicity_zero_iff_not_support τ.ker x).mpr hx
    rw [h0]
    exact zero_le

theorem closed_immersion_dim_strictly_decreases {k : Type u} [Field k]
    {X X' : Scheme.{u}} (p : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion τ] [Nonempty ↥X]
    (existence_of_differentiable_determinant_function : gen_generic_preservation τ.ker) :
    scheme_dim X < scheme_dim X' := by
  have hfin : topologicalKrullDim ↥X' < ⊤ :=
    quasi_compact_locally_finite_type_krull_dim_lt_top p ‹AlgebraicGeometry.LocallyOfFiniteType p›
      ‹AlgebraicGeometry.QuasiCompact p›
  have h_next_component : Topology.IsClosedEmbedding ⇑τ.base :=
    AlgebraicGeometry.Scheme.Hom.isClosedEmbedding τ
  obtain ⟨z⟩ := ‹Nonempty ↥X›
  refine closed_subscheme_homeomorphic_krull_dim_lt X' X (Set.range ⇑τ.base) h_next_component.isClosed_range
    ⟨τ.base z, z, rfl⟩ ?_ hfin h_next_component.toIsEmbedding.toHomeomorph
  intro C hC hsub
  exact existence_of_differentiable_determinant_function C hC (hsub.trans τ.range_subset_ker_support)

end ideal_sheaf_smooth_resolution
