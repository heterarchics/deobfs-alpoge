import Mathlib
import Background.pushforward_ideal_filtration
import Background.smooth_invariant_properties
import Background.base_change_pullback
import Background.koszul_transition_maps
import Background.pullback_flat_equivalence
import Background.ideal_sheaf_support_5
import Background.filtration_center_data
import Background.pullback_naturality
import Background.scheme_tower_limits
import Background.scheme_iso_vanishing_ideal
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem point_not_in_top_ideal_support {A C : Scheme.{u}} (h : A ⟶ C) (x : ↥A) :
    x ∉ ((⊤ : C.IdealSheafData).comap h).support := by
  rw [Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.support_top]
  intro hx
  have hx' : x ∈ ((⊥ : TopologicalSpace.Closeds ↥A) : Set ↥A) := hx
  simp at hx'

theorem chain_centers_not_top {X : Scheme.{u}} (s : blowup_sequence X)
    (h : stratification_lift (𝟙 X) s s) :
    ∀ i : ℕ, i < s.length → s.center i ≠ ⊤ := by
  obtain ⟨r, _e, _hlt, hmono, htop, hsupp, -⟩ := h
  have h_index_le_rank : ∀ i : ℕ, i ≤ s.length → i ≤ r i := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have h1 : r n < r (n + 1) := hmono n (n + 1) hn (Nat.lt_succ_self n)
      have h2 : n ≤ r n := ih (Nat.le_of_succ_le hn)
      omega
  have h_r_add_d_le : ∀ d i : ℕ, i + d = s.length → r i + d ≤ s.length := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hii : i = s.length := by omega
      subst hii
      rw [htop]
      omega
    | succ m ih =>
      intro i hi
      have hi1 : (i + 1) + m = s.length := by omega
      have h2 := ih (i + 1) hi1
      have h3 : r i < r (i + 1) := hmono i (i + 1) (by omega) (Nat.lt_succ_self i)
      omega
  have h_r_id : ∀ i : ℕ, i ≤ s.length → r i = i := by
    intro i hi
    have h1 := h_index_le_rank i hi
    have h2 := h_r_add_d_le (s.length - i) i (by omega)
    omega
  intro i hi hc
  obtain ⟨x, hx⟩ := (hsupp i hi).mpr ⟨i, hi, h_r_id i hi.le⟩
  rw [hc] at hx
  exact point_not_in_top_ideal_support _ x hx

theorem smooth_invariant_family_universe.boundary_centers_not_top (B : smooth_invariant_family_universe.{u}) (hB : smooth_invariant_open_immersion_property B)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    ∀ i : ℕ, i < (B k Y p).length → (B k Y p).center i ≠ ⊤ :=
  chain_centers_not_top (B k Y p) (hB k Y Y p p (𝟙 Y) (Category.id_comp p))

theorem boundary_is_valid (B : smooth_invariant_family_universe.{u}) : smooth_invariant_unique B := by
  intro open_immersion_iso hfe F hF k _ _ X f _ _ _ K _ _ _ _
  obtain ⟨W, c, g, affine_open_image, h_witness_30, h_obtained_7, h_shifted_cond, h_final_condition, h_obtain_tuple, h_witness_component_2, h_extra_4, cond_11, witness_element, exists_index_x,
    smooth_cover_component, h_smooth_cover, h_smooth_cover_3⟩ := existence_smooth_cover_reduced X f K
  have := affine_open_image
  have := h_witness_30
  have := h_obtained_7
  have := h_shifted_cond
  have := h_final_condition
  have := h_obtain_tuple
  have := h_witness_component_2
  have := h_extra_4
  have := cond_11
  have := witness_element
  have := exists_index_x
  have := smooth_cover_component
  have h0 : morphism_respects_complexes (base_change_projection_to_X f K)
      ((F k X f).pullback_koszul_complex (base_change_projection_to_X f K)) (F k X f) :=
    pullback_sequence_relation _ _
  have hw : morphism_respects_complexes g
      (((F k X f).pullback_koszul_complex (base_change_projection_to_X f K)).pullback_koszul_complex g)
      ((F k X f).pullback_koszul_complex (base_change_projection_to_X f K)) :=
    pullback_sequence_relation _ _
  have hcomp := hw.comp h0
  rw [h_smooth_cover_3] at hcomp
  have h_local_bound_5 : morphism_respects_complexes c (B k W (c ≫ f)) (F k X f) :=
    hF k X f W (c ≫ f) c rfl AlgebraicGeometry.Surjective.surj
  have weighted_sum_bound_sieve_approximation_implications : morphism_respects_complexes (base_change_projection_to_X (c ≫ f) K)
      (B K (base_change_along_field_ext (c ≫ f) K) (base_change_projection_to_SpecK (c ≫ f) K)) (B k W (c ≫ f)) :=
    hfe k W (c ≫ f) K
  have h_unique_comp := hcomp.unique_2 (weighted_sum_bound_sieve_approximation_implications.comp h_local_bound_5)
  have h_boundary_centers := smooth_invariant_family_universe.boundary_centers_not_top B open_immersion_iso K (base_change_along_field_ext (c ≫ f) K)
      (base_change_projection_to_SpecK (c ≫ f) K)
  have q_exists := (blowup_sequence.filtration_isomorphic.cover_refinement h_unique_comp).trans (blowup_sequence.cover_refinement_exists _ h_boundary_centers)
  have h₂ : morphism_respects_complexes g (B K (base_change_along_field_ext (c ≫ f) K) (base_change_projection_to_SpecK (c ≫ f) K))
      (F K (base_change_along_field_ext f K) (base_change_projection_to_SpecK f K)) :=
    hF K (base_change_along_field_ext f K) (base_change_projection_to_SpecK f K) (base_change_along_field_ext (c ≫ f) K)
      (base_change_projection_to_SpecK (c ≫ f) K) g h_smooth_cover AlgebraicGeometry.Surjective.surj
  have hdesc := morphism_respects_complexes.pair_growth_function hw.cover_refinement h₂ q_exists
  exact h0.weak_morphism_implies_morphism.lift_equiv_trans hdesc

end ideal_sheaf_smooth_resolution

end
