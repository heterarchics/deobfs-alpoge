import Mathlib
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.flat_morphism_reindex
import Background.irreducible_components_topology
import Background.flat_map_irreducible_comp
import Background.flat_generalizing_map
import Background.single_step_resolution
import Background.noetherian_scheme_chain
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.noetherian_scheme_immersion
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem subscheme_pullback_exists {X X' : Scheme.{u}} (f : X' ⟶ X)
    (I : X.IdealSheafData) :
    ∃ g : (I.comap f).subscheme ⟶ I.subscheme,
      g ≫ I.subschemeι = (I.comap f).subschemeι ≫ f ∧
        IsPullback g (I.comap f).subschemeι I.subschemeι f := by
  have existence_of_differentiable_determinant_function : Scheme.Hom.ker (I.comap f).subschemeι
      = Scheme.Hom.ker (pullback.fst f I.subschemeι) :=
    (Scheme.IdealSheafData.ker_subschemeι _).trans rfl
  obtain ⟨u, subscheme_morphism⟩ : ∃ u : (I.comap f).subscheme ⟶ pullback f I.subschemeι,
      u ≫ pullback.fst f I.subschemeι = (I.comap f).subschemeι :=
    ⟨IsClosedImmersion.lift _ _ existence_of_differentiable_determinant_function.ge, IsClosedImmersion.lift_fac _ _ existence_of_differentiable_determinant_function.ge⟩
  obtain ⟨v, pullback_exists⟩ : ∃ v : pullback f I.subschemeι ⟶ (I.comap f).subscheme,
      v ≫ (I.comap f).subschemeι = pullback.fst f I.subschemeι :=
    ⟨IsClosedImmersion.lift _ _ existence_of_differentiable_determinant_function.le, IsClosedImmersion.lift_fac _ _ existence_of_differentiable_determinant_function.le⟩
  have huv : u ≫ v = 𝟙 _ := by
    apply (cancel_mono (I.comap f).subschemeι).1
    rw [Category.assoc, pullback_exists, subscheme_morphism, Category.id_comp]
  have hvu : v ≫ u = 𝟙 _ := by
    apply (cancel_mono (pullback.fst f I.subschemeι)).1
    rw [Category.assoc, subscheme_morphism, pullback_exists, Category.id_comp]
  have hw : (I.comap f).subschemeι ≫ f
      = (u ≫ pullback.snd f I.subschemeι) ≫ I.subschemeι := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, subscheme_morphism]
  refine ⟨u ≫ pullback.snd f I.subschemeι, hw.symm, ?_⟩
  exact (IsPullback.of_iso_pullback ⟨hw⟩
    (⟨u, v, huv, hvu⟩ : (I.comap f).subscheme ≅ pullback f I.subschemeι) subscheme_morphism rfl).flip

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {y_prime_lft : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType y_prime_lft]

namespace nash_blowing_up_data

theorem noetherian_space_from_structure (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (i : ℕ) (hi : i ≤ S.edge_length) :
    TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i) := by
  have : AlgebraicGeometry.IsNoetherian (S.step_three i) := S.noetherian_at_index i hi
  exact S.noetherian_space_transfer i inferInstance

theorem reduced_stratum_of_reindex (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) [AlgebraicGeometry.IsReduced Y]
    (i : ℕ) (hi : i ≤ S.edge_length) : AlgebraicGeometry.IsReduced (S.tower_subscheme i) :=
  S.reduced_at_each_stage (fun j hj => S.noetherian_at_index j hj) i hi

end nash_blowing_up_data

namespace flat_morphism_data

variable {S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma} {S' : nash_blowing_up_data k' Y' y_prime_lft}

theorem support_membership_preserved_under_morphism (F : flat_morphism_data S S') (j : ℕ) (hj : j < S'.edge_length)
    (y : ↥(S'.tower_subscheme j)) :
    (S'.tower_subscheme_inclusion j) y ∈ (↑(S'.center_ideal_data j).support : Set ↥(S'.step_three j)) ↔
      (S.tower_subscheme_inclusion (F.reindex j)) ((F.reindex_pullback_morphism j hj.le) y) ∈
        (↑(S.center_ideal_data (F.reindex j)).support : Set ↥(S.step_three (F.reindex j))) := by
  have hcomp : (S.tower_subscheme_inclusion (F.reindex j)) ((F.reindex_pullback_morphism j hj.le) y)
      = (F.teichmuller_alg_hom j hj.le) ((S'.tower_subscheme_inclusion j) y) :=
    congrArg (fun f : S'.tower_subscheme j ⟶ S.step_three (F.reindex j) => f y)
      (F.reindex_pullback_commutes j hj.le)
  rw [F.center_eq j hj, ideal_sheaf_smooth_resolution.support_comap_eq_preimage, Set.mem_preimage, hcomp]

theorem open_set_preimage_under_morphism (F : flat_morphism_data S S') (j : ℕ) (hj : j < S'.edge_length) :
    S'.union_of_family j =
      (fun x : ↥(S'.tower_subscheme j) => (F.reindex_pullback_morphism j hj.le) x) ⁻¹'
        S.union_of_family (F.reindex j) := by
  have := F.reindex_pullback_flat j hj.le
  have h_zero_locus_prop := F.support_membership_preserved_under_morphism j hj
  have hclosed : IsClosed
      ((fun z : ↥(S.tower_subscheme (F.reindex j)) => (S.tower_subscheme_inclusion (F.reindex j)) z) ⁻¹'
        (↑(S.center_ideal_data (F.reindex j)).support : Set ↥(S.step_three (F.reindex j)))) := by
    rw [← ideal_sheaf_smooth_resolution.support_comap_eq_preimage]
    exact ((S.center_ideal_data (F.reindex j)).comap (S.tower_subscheme_inclusion (F.reindex j))).support.2
  refine Set.ext fun x => ?_
  simp only [Set.mem_preimage, S'.union_of_family_eq j, S.union_of_family_eq (F.reindex j), Set.mem_sUnion]
  constructor
  · rintro ⟨C', hC', h_c_prime⟩
    rw [S'.good_irreducible_components_iff_nash_blowing_up_tower] at hC'
    obtain ⟨hirr, hsub⟩ := hC'
    refine ⟨closure ((fun z : ↥(S'.tower_subscheme j) => (F.reindex_pullback_morphism j hj.le) z) '' C'), ?_, ?_⟩
    · rw [S.good_irreducible_components_iff_nash_blowing_up_tower]
      refine ⟨ideal_sheaf_smooth_resolution.flat_map_preserves_irreducible_components _ hirr, ?_⟩
      rw [Set.image_subset_iff]
      refine closure_minimal ?_ hclosed
      rintro _ ⟨y, hy, rfl⟩
      exact (h_zero_locus_prop y).1 (hsub ⟨y, hy, rfl⟩)
    · exact subset_closure ⟨x, h_c_prime, rfl⟩
  · rintro ⟨C, hC, hxC⟩
    rw [S.good_irreducible_components_iff_nash_blowing_up_tower] at hC
    obtain ⟨hirr, hsub⟩ := hC
    obtain ⟨C', hc_prime_left, h_c_prime, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ :=
      (ideal_sheaf_smooth_resolution.flat_map_irreducible_component_membership (F.reindex_pullback_morphism j hj.le) hirr x).1 hxC
    refine ⟨C', ?_, h_c_prime⟩
    rw [S'.good_irreducible_components_iff_nash_blowing_up_tower]
    refine ⟨hc_prime_left, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    refine (h_zero_locus_prop y).2 ?_
    have hgy : (F.reindex_pullback_morphism j hj.le) y ∈ C := by
      rw [← nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
      exact subset_closure ⟨y, hy, rfl⟩
    exact hsub ⟨_, hgy, rfl⟩

theorem closed_set_preimage_under_morphism (F : flat_morphism_data S S') (j : ℕ) (hj : j < S'.edge_length) :
    (↑(S'.closure_as_closed_set j) : Set ↥(S'.tower_subscheme j)) =
      (fun x : ↥(S'.tower_subscheme j) => (F.reindex_pullback_morphism j hj.le) x) ⁻¹'
        (↑(S.closure_as_closed_set (F.reindex j)) : Set ↥(S.tower_subscheme (F.reindex j))) := by
  have : TopologicalSpace.NoetherianSpace ↥(S'.tower_subscheme j) :=
    S'.noetherian_space_from_structure j hj.le
  have : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme (F.reindex j)) :=
    S.noetherian_space_from_structure (F.reindex j) (F.reindex_bounded_reindex_filtration_pullback hj.le)
  rw [S'.closure_equals_union j, S.closure_equals_union (F.reindex j), F.open_set_preimage_under_morphism j hj]

theorem sheaf_comap_under_morphism (F : flat_morphism_data S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.edge_length) :
    S'.vanishing_ideal_data j = (S.vanishing_ideal_data (F.reindex j)).comap (F.reindex_pullback_morphism j hj.le) := by
  have : TopologicalSpace.NoetherianSpace ↥(S'.tower_subscheme j) :=
    S'.noetherian_space_from_structure j hj.le
  have : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme (F.reindex j)) :=
    S.noetherian_space_from_structure (F.reindex j) (F.reindex_bounded_reindex_filtration_pullback hj.le)
  have := S'.reduced_stratum_of_reindex j hj.le
  have := S.reduced_stratum_of_reindex (F.reindex j) (F.reindex_bounded_reindex_filtration_pullback hj.le)
  have := F.reindex_pullback_flat j hj.le
  have hS : S.good_irreducible_components_nash_blowing_up_tower (F.reindex j) ⊆
      irreducibleComponents ↥(S.tower_subscheme (F.reindex j)) :=
    fun C hC => ((S.good_irreducible_components_iff_nash_blowing_up_tower (F.reindex j) C).1 hC).1
  have morphism_evaluation_at_points : (↑(S.closure_as_closed_set (F.reindex j)) : Set ↥(S.tower_subscheme (F.reindex j)))
      = ⋃₀ S.good_irreducible_components_nash_blowing_up_tower (F.reindex j) := by
    rw [S.closure_equals_union (F.reindex j)]
    exact S.union_of_family_eq (F.reindex j)
  have hZ' : (↑(S'.closure_as_closed_set j) : Set ↥(S'.tower_subscheme j))
      = ⇑(F.reindex_pullback_morphism j hj.le).base ⁻¹' (⋃₀ S.good_irreducible_components_nash_blowing_up_tower (F.reindex j)) := by
    have h := F.closed_set_preimage_under_morphism j hj
    rw [S.closure_equals_union (F.reindex j), S.union_of_family_eq (F.reindex j)] at h
    exact h
  rw [S'.vanishing_ideal_eq j, S.vanishing_ideal_eq (F.reindex j)]
  exact (vanishing_ideal_comap_under_flat_morphism (F.reindex_pullback_morphism j hj.le)
    (S := S.good_irreducible_components_nash_blowing_up_tower (F.reindex j)) (Z := S.closure_as_closed_set (F.reindex j))
    (Z' := S'.closure_as_closed_set j) hS morphism_evaluation_at_points hZ').symm

theorem exists_pullback_square (F : flat_morphism_data S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.edge_length) :
    ∃ g : S'.vanishing_subscheme_nash_blowing_up_tower j ⟶ S.vanishing_subscheme_nash_blowing_up_tower (F.reindex j),
      g ≫ S.vanishing_subscheme_inclusion_nash_blowing_up_tower (F.reindex j) = S'.vanishing_subscheme_inclusion_nash_blowing_up_tower j ≫ F.reindex_pullback_morphism j hj.le ∧
        IsPullback g (S'.vanishing_subscheme_inclusion_nash_blowing_up_tower j) (S.vanishing_subscheme_inclusion_nash_blowing_up_tower (F.reindex j)) (F.reindex_pullback_morphism j hj.le) := by
  have key : ∀ J : (S'.tower_subscheme j).IdealSheafData,
      J = (S.vanishing_ideal_data (F.reindex j)).comap (F.reindex_pullback_morphism j hj.le) →
      ∃ g : J.subscheme ⟶ (S.vanishing_ideal_data (F.reindex j)).subscheme,
        g ≫ (S.vanishing_ideal_data (F.reindex j)).subschemeι =
            J.subschemeι ≫ F.reindex_pullback_morphism j hj.le ∧
          IsPullback g J.subschemeι (S.vanishing_ideal_data (F.reindex j)).subschemeι
            (F.reindex_pullback_morphism j hj.le) := by
    rintro J rfl
    exact subscheme_pullback_exists _ _
  exact key (S'.vanishing_ideal_data j) (F.sheaf_comap_under_morphism j hj)

def pullback_morphism (F : flat_morphism_data S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.edge_length) :
    S'.vanishing_subscheme_nash_blowing_up_tower j ⟶ S.vanishing_subscheme_nash_blowing_up_tower (F.reindex j) :=
  (F.exists_pullback_square j hj).choose

theorem pullback_morphism_commutes (F : flat_morphism_data S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.edge_length) :
    F.pullback_morphism j hj ≫ S.vanishing_subscheme_inclusion_nash_blowing_up_tower (F.reindex j) =
      S'.vanishing_subscheme_inclusion_nash_blowing_up_tower j ≫ F.reindex_pullback_morphism j hj.le :=
  (F.exists_pullback_square j hj).choose_spec.1

theorem pullback_morphism_commutes_postcompose (F : flat_morphism_data S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.edge_length) {Z : Scheme.{u}}
    (h : S.tower_subscheme (F.reindex j) ⟶ Z) :
    F.pullback_morphism j hj ≫ S.vanishing_subscheme_inclusion_nash_blowing_up_tower (F.reindex j) ≫ h =
      S'.vanishing_subscheme_inclusion_nash_blowing_up_tower j ≫ F.reindex_pullback_morphism j hj.le ≫ h := by
  rw [← Category.assoc, F.pullback_morphism_commutes j hj, Category.assoc]

theorem pullback_morphism_is_pullback (F : flat_morphism_data S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.edge_length) :
    IsPullback (F.pullback_morphism j hj) (S'.vanishing_subscheme_inclusion_nash_blowing_up_tower j) (S.vanishing_subscheme_inclusion_nash_blowing_up_tower (F.reindex j))
      (F.reindex_pullback_morphism j hj.le) :=
  (F.exists_pullback_square j hj).choose_spec.2

theorem vanishing_locus_preimage_reindex_filtration_pullback (F : flat_morphism_data S S') (j : ℕ) (hj : j < S'.edge_length) :
    S'.complement_open_set j = (F.reindex_pullback_morphism j hj.le) ⁻¹ᵁ (S.complement_open_set (F.reindex j)) := by
  refine TopologicalSpace.Opens.ext ?_
  have h1 : (↑(S'.complement_open_set j) : Set ↥(S'.tower_subscheme j))
      = (↑(S'.closure_as_closed_set j) : Set ↥(S'.tower_subscheme j))ᶜ := S'.complement_open_eq j
  have h2 : (↑((F.reindex_pullback_morphism j hj.le) ⁻¹ᵁ (S.complement_open_set (F.reindex j)))
        : Set ↥(S'.tower_subscheme j))
      = (fun x : ↥(S'.tower_subscheme j) => (F.reindex_pullback_morphism j hj.le) x) ⁻¹'
        (↑(S.complement_open_set (F.reindex j)) : Set ↥(S.tower_subscheme (F.reindex j))) := rfl
  rw [h1, h2, S.complement_open_eq (F.reindex j), Set.preimage_compl,
    F.closed_set_preimage_under_morphism j hj]

theorem empty_if_no_matching_index (F : flat_morphism_data S S') (s : ℕ) (hs : s < S.edge_length)
    (vanishing_set_empty : ∀ j, j < S'.edge_length → F.reindex j ≠ s) (P : Scheme.{u})
    (q : P ⟶ S.vanishing_subscheme_nash_blowing_up_tower s) (p : P ⟶ S'.ambient_affine_space)
    (hcomm : q ≫ S.vanishing_subscheme_inclusion_nash_blowing_up_tower s ≫ S.tower_subscheme_inclusion s ≫ S.chain_from_embedding.stratum_inclusion s = p ≫ F.ambient_map) :
    IsEmpty ↥P := by
  have : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme s) :=
    S.noetherian_space_from_structure s hs.le
  constructor
  intro x
  have h_sqrt_sq_eq : (q ≫ S.vanishing_subscheme_inclusion_nash_blowing_up_tower s ≫ S.tower_subscheme_inclusion s) ≫ S.chain_from_embedding.stratum_inclusion s = p ≫ F.ambient_map := by
    simp only [Category.assoc]
    exact hcomm
  have hpb := IsPullback.of_hasPullback (S.chain_from_embedding.stratum_inclusion s) F.ambient_map
  have hcomap := F.reindex_injective s hs vanishing_set_empty
    (pullback (S.chain_from_embedding.stratum_inclusion s) F.ambient_map)
    (pullback.fst (S.chain_from_embedding.stratum_inclusion s) F.ambient_map)
    (pullback.snd (S.chain_from_embedding.stratum_inclusion s) F.ambient_map) hpb
  have hwf : hpb.lift _ _ h_sqrt_sq_eq ≫ pullback.fst (S.chain_from_embedding.stratum_inclusion s) F.ambient_map
      = q ≫ S.vanishing_subscheme_inclusion_nash_blowing_up_tower s ≫ S.tower_subscheme_inclusion s := hpb.lift_fst _ _ h_sqrt_sq_eq
  have existence_special_eigenvector : (pullback.fst (S.chain_from_embedding.stratum_inclusion s) F.ambient_map) ((hpb.lift _ _ h_sqrt_sq_eq) x)
      = (S.tower_subscheme_inclusion s) ((S.vanishing_subscheme_inclusion_nash_blowing_up_tower s) (q x)) :=
    congrArg (fun f : P ⟶ S.step_three s => f x) hwf
  have hfl : (S.vanishing_subscheme_inclusion_nash_blowing_up_tower s) (q x) ∈ S.union_of_family s := by
    have h1 : (S.vanishing_subscheme_inclusion_nash_blowing_up_tower s) (q x) ∈ (↑(S.vanishing_ideal_data s).support : Set ↥(S.tower_subscheme s)) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨q x, rfl⟩
    rw [S.vanishing_ideal_eq s] at h1
    have h2 := (Scheme.IdealSheafData.coe_support_vanishingIdeal (S.closure_as_closed_set s)).le h1
    rw [S.closure_equals_union s] at h2
    exact h2
  have hmem : (S.tower_subscheme_inclusion s) ((S.vanishing_subscheme_inclusion_nash_blowing_up_tower s) (q x)) ∈
      (↑(S.center_ideal_data s).support : Set ↥(S.step_three s)) :=
    S.image_in_support s ⟨_, hfl, rfl⟩
  have pair_in_set : (hpb.lift _ _ h_sqrt_sq_eq) x ∈ (↑((S.center_ideal_data s).comap
      (pullback.fst (S.chain_from_embedding.stratum_inclusion s) F.ambient_map)).support
        : Set ↥(pullback (S.chain_from_embedding.stratum_inclusion s) F.ambient_map)) := by
    rw [ideal_sheaf_smooth_resolution.support_comap_eq_preimage, Set.mem_preimage, existence_special_eigenvector]
    exact hmem
  rw [hcomap] at pair_in_set
  simp at pair_in_set

end flat_morphism_data

end ideal_sheaf_smooth_resolution

end
