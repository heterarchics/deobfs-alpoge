import Mathlib
import Background.flat_morphism_reindex
import Background.scheme_stratum_pullback
import Background.ideal_sheaf_pullback_5
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace flat_morphism_data

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {y_prime_lft : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType y_prime_lft]
  {S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma} {S' : nash_blowing_up_data k' Y' y_prime_lft}

private theorem ideal_map_equals_kernel_of_composed {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) :
    I.map f = Scheme.Hom.ker (I.subschemeι ≫ f) := rfl

theorem filtration_ideal_compat (F : flat_morphism_data S S') (j : ℕ) (hj : j < S'.edge_length) :
    S'.ideal_sheaf_comap j =
      (S.ideal_sheaf_comap (F.reindex j)).comap (F.reindex_pullback_morphism j hj.le) := by
  have h1 : S'.center_ideal_data j
      = (S.center_ideal_data (F.reindex j)).comap (F.teichmuller_alg_hom j hj.le) := F.center_eq j hj
  have h2 : F.reindex_pullback_morphism j hj.le ≫ S.tower_subscheme_inclusion (F.reindex j)
      = S'.tower_subscheme_inclusion j ≫ F.teichmuller_alg_hom j hj.le := F.reindex_pullback_commutes j hj.le
  calc S'.ideal_sheaf_comap j = (S'.center_ideal_data j).comap (S'.tower_subscheme_inclusion j) := rfl
    _ = ((S.center_ideal_data (F.reindex j)).comap (F.teichmuller_alg_hom j hj.le)).comap (S'.tower_subscheme_inclusion j) := by
        rw [h1]
    _ = (S.center_ideal_data (F.reindex j)).comap (S'.tower_subscheme_inclusion j ≫ F.teichmuller_alg_hom j hj.le) := by
        simp [Scheme.IdealSheafData.comap_comp]
    _ = (S.center_ideal_data (F.reindex j)).comap
          (F.reindex_pullback_morphism j hj.le ≫ S.tower_subscheme_inclusion (F.reindex j)) := by rw [h2]
    _ = ((S.center_ideal_data (F.reindex j)).comap (S.tower_subscheme_inclusion (F.reindex j))).comap
          (F.reindex_pullback_morphism j hj.le) := by simp [Scheme.IdealSheafData.comap_comp]
    _ = (S.ideal_sheaf_comap (F.reindex j)).comap (F.reindex_pullback_morphism j hj.le) := rfl

theorem filtration_radical_compat (F : flat_morphism_data S S') (j : ℕ) (hj : j < S'.edge_length) :
    S'.kernel_ideal_sheaf j =
      (S.kernel_ideal_sheaf (F.reindex j)).comap (F.reindex_pullback_morphism j hj.le) := by
  have homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat (F.reindex_pullback_morphism j hj.le) := F.reindex_pullback_flat j hj.le
  have h_noetherian_adjoin : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme (F.reindex j)) :=
    S.noetherian_space_from_structure (F.reindex j) (F.reindex_bounded_reindex_filtration_pullback hj.le)
  have hqc : AlgebraicGeometry.QuasiCompact (S.complement_open_set (F.reindex j)).ι :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hpb : IsPullback (F.reindex_pullback_morphism j hj.le ∣_ S.complement_open_set (F.reindex j))
      ((F.reindex_pullback_morphism j hj.le ⁻¹ᵁ S.complement_open_set (F.reindex j)).ι)
      (S.complement_open_set (F.reindex j)).ι (F.reindex_pullback_morphism j hj.le) :=
    AlgebraicGeometry.isPullback_morphismRestrict _ _
  have key := ideal_map_comap_pullback_square hpb
      ((S.ideal_sheaf_comap (F.reindex j)).comap (S.complement_open_set (F.reindex j)).ι)
  have htrace : S'.ideal_sheaf_comap j
      = (S.ideal_sheaf_comap (F.reindex j)).comap (F.reindex_pullback_morphism j hj.le) :=
    F.filtration_ideal_compat j hj
  have hcomap :
      ((S.ideal_sheaf_comap (F.reindex j)).comap (S.complement_open_set (F.reindex j)).ι).comap
          (F.reindex_pullback_morphism j hj.le ∣_ S.complement_open_set (F.reindex j))
        = (S'.ideal_sheaf_comap j).comap
            ((F.reindex_pullback_morphism j hj.le ⁻¹ᵁ S.complement_open_set (F.reindex j)).ι) := by
    rw [htrace, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hpb.w]
  rw [S'.kernel_ideal_sheaf_eq j, S.kernel_ideal_sheaf_eq (F.reindex j),
    ← ideal_map_equals_kernel_of_composed (S'.complement_open_set j).ι, ← ideal_map_equals_kernel_of_composed (S.complement_open_set (F.reindex j)).ι,
    F.vanishing_locus_preimage_reindex_filtration_pullback j hj, key, hcomap]

end flat_morphism_data

end ideal_sheaf_smooth_resolution

end
