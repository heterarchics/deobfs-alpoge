import Mathlib
import Background.ideal_sheaf_localization
import Background.noetherian_affine_morphisms

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

variable {α : Type*} [TopologicalSpace α]

private theorem ker_radical_eq_ker_reduced {R S : Type*} [CommRing R] [CommRing S] [_root_.IsReduced S]
    (φ : R →+* S) : (RingHom.ker φ).radical = RingHom.ker φ := by
  refine le_antisymm ?_ Ideal.le_radical
  rintro x ⟨n, hn⟩
  rw [RingHom.mem_ker] at hn ⊢
  have hx : φ x ^ n = 0 := by rw [← map_pow]; exact hn
  exact IsNilpotent.eq_zero ⟨n, hx⟩

theorem union_irreducible_components_is_closed [NoetherianSpace α]
    {S : Set (Set α)} (hS : S ⊆ irreducibleComponents α) :
    IsClosed (⋃₀ S) := by
  have hfin : S.Finite :=
    Set.Finite.subset (by apply NoetherianSpace.finite_irreducibleComponents) hS
  rw [Set.sUnion_eq_biUnion]
  refine hfin.isClosed_biUnion ?_
  intro s hs
  apply isClosed_of_mem_irreducibleComponents
  exact hS hs

theorem complement_of_non_S_irreducible_components_is_open [NoetherianSpace α]
    (S : Set (Set α)) :
    IsOpen ((⋃₀ (irreducibleComponents α \ S))ᶜ) :=
  (union_irreducible_components_is_closed Set.sdiff_subset).isOpen_compl

theorem complement_of_non_S_irreducible_components_subset_union_S (S : Set (Set α)) :
    (⋃₀ (irreducibleComponents α \ S))ᶜ ⊆ ⋃₀ S := by
  intro x hx
  rw [Set.mem_compl_iff] at hx
  have hmem : x ∈ irreducibleComponent x := by apply mem_irreducibleComponent
  have hcomp : irreducibleComponent x ∈ irreducibleComponents α := by
    apply irreducibleComponent_mem_irreducibleComponents
  by_cases hC : irreducibleComponent x ∈ S
  · exact ⟨irreducibleComponent x, hC, hmem⟩
  · exact (hx ⟨irreducibleComponent x, ⟨hcomp, hC⟩, hmem⟩).elim

theorem closure_complement_equals_union_S [NoetherianSpace α]
    {S : Set (Set α)} (hS : S ⊆ irreducibleComponents α) :
    closure ((⋃₀ (irreducibleComponents α \ S))ᶜ) = ⋃₀ S := by
  have h_in_closure_2 : IsClosed (⋃₀ (irreducibleComponents α \ S)) :=
    union_irreducible_components_is_closed Set.sdiff_subset
  apply Set.Subset.antisymm
  · exact closure_minimal (complement_of_non_S_irreducible_components_subset_union_S S)
      (union_irreducible_components_is_closed hS)
  · rintro x ⟨C, hCS, hxC⟩
    have h_max_irred : C ∈ irreducibleComponents α := hS hCS
    have irreducible_map : IsIrreducible C := h_max_irred.1
    have hnot : ¬ C ⊆ ⋃₀ (irreducibleComponents α \ S) := by
      intro hsub
      have hfin : (irreducibleComponents α \ S).Finite :=
        Set.Finite.subset (by apply NoetherianSpace.finite_irreducibleComponents)
          Set.sdiff_subset
      obtain ⟨D, hD, hCD⟩ := isIrreducible_iff_sUnion_isClosed.mp irreducible_map hfin.toFinset
        (fun z hz => isClosed_of_mem_irreducibleComponents z (hfin.mem_toFinset.mp hz).1)
        (by rwa [hfin.coe_toFinset])
      have hD' : D ∈ irreducibleComponents α \ S := hfin.mem_toFinset.mp hD
      have h_irred_poly : D ⊆ C := h_max_irred.2 hD'.1.1 hCD
      exact hD'.2 (by rw [Set.Subset.antisymm h_irred_poly hCD]; exact hCS)
    obtain ⟨y, h_c_exists_3, poly_arg_vanishes⟩ := Set.not_subset.mp hnot
    rw [mem_closure_iff]
    intro o ho hxo
    obtain ⟨z, hz, h_cross_block, h_z_eq⟩ := irreducible_map.2 o (⋃₀ (irreducibleComponents α \ S))ᶜ ho
      h_in_closure_2.isOpen_compl ⟨x, hxC, hxo⟩ ⟨y, h_c_exists_3, poly_arg_vanishes⟩
    exact ⟨z, h_cross_block, h_z_eq⟩

theorem vanishing_ideal_respects_coequality {X : Scheme.{u}} {Z₁ Z₂ : Closeds ↥X}
    (h : (Z₁ : Set ↥X) = (Z₂ : Set ↥X)) :
    Scheme.IdealSheafData.vanishingIdeal Z₁ = Scheme.IdealSheafData.vanishingIdeal Z₂ := by
  have morphism_evaluation_at_points : Z₁ = Z₂ := SetLike.coe_injective h
  rw [morphism_evaluation_at_points]

def open_from_complement_of_irreducible_components (X : Scheme.{u}) [NoetherianSpace ↥X] (S : Set (Set ↥X)) : X.Opens :=
  ⟨(⋃₀ (irreducibleComponents ↥X \ S))ᶜ,
    complement_of_non_S_irreducible_components_is_open S⟩

@[simp]
theorem open_from_complement_coeq (X : Scheme.{u}) [NoetherianSpace ↥X] (S : Set (Set ↥X)) :
    (open_from_complement_of_irreducible_components X S : Set ↥X) = (⋃₀ (irreducibleComponents ↥X \ S))ᶜ :=
  rfl

private theorem kernel_is_radical_for_reduced_source {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.IsReduced X] :
    (Scheme.Hom.ker g).radical = Scheme.Hom.ker g := by
  refine le_antisymm ?_ (Scheme.IdealSheafData.le_radical _)
  show (Scheme.Hom.ker g).radical ≤
    Scheme.IdealSheafData.ofIdeals fun U => RingHom.ker (CommRingCat.Hom.hom (g.app U.1))
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
  intro U
  have := AlgebraicGeometry.IsReduced.component_reduced (X := X) (g ⁻¹ᵁ U.1)
  have hle : (Scheme.Hom.ker g).ideal U ≤ RingHom.ker (CommRingCat.Hom.hom (g.app U.1)) := by
    unfold AlgebraicGeometry.Scheme.Hom.ker
    exact Scheme.IdealSheafData.ideal_ofIdeals_le _ U
  rw [Scheme.IdealSheafData.radical_ideal]
  calc ((Scheme.Hom.ker g).ideal U).radical
      ≤ (RingHom.ker (CommRingCat.Hom.hom (g.app U.1))).radical := Ideal.radical_mono hle
    _ = RingHom.ker (CommRingCat.Hom.hom (g.app U.1)) := ker_radical_eq_ker_reduced _

private theorem kernel_equals_vanishing_ideal_when_support_matches {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.IsReduced X] {Z : Closeds ↥Y}
    (morphism_evaluation_at_points : ((Scheme.Hom.ker g).support : Set ↥Y) = (Z : Set ↥Y)) :
    Scheme.Hom.ker g = Scheme.IdealSheafData.vanishingIdeal Z := by
  rw [← vanishing_ideal_respects_coequality morphism_evaluation_at_points, Scheme.IdealSheafData.vanishingIdeal_support,
    kernel_is_radical_for_reduced_source g]

theorem vanishing_ideal_comap_under_flat_morphism {X X' : Scheme.{u}} (f : X' ⟶ X)
    [AlgebraicGeometry.IsReduced X] [AlgebraicGeometry.IsReduced X']
    [NoetherianSpace ↥X] [NoetherianSpace ↥X'] [AlgebraicGeometry.Flat f]
    {S : Set (Set ↥X)} (hS : S ⊆ irreducibleComponents ↥X)
    {Z : Closeds ↥X} (morphism_evaluation_at_points : (Z : Set ↥X) = ⋃₀ S)
    {Z' : Closeds ↥X'} (hZ' : (Z' : Set ↥X') = f.base ⁻¹' (⋃₀ S)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap f =
      Scheme.IdealSheafData.vanishingIdeal Z' := by
  have integral_valued_implies_bounded_denominator : QuasiCompact (open_from_complement_of_irreducible_components X S).ι :=
    ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have norm_inv_two_rat_le_one : QuasiCompact (f ⁻¹ᵁ open_from_complement_of_irreducible_components X S).ι :=
    ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have h_closure_eq_2 : closure ((open_from_complement_of_irreducible_components X S : X.Opens) : Set ↥X) = (Z : Set ↥X) := by
    rw [open_from_complement_coeq, morphism_evaluation_at_points]
    exact closure_complement_equals_union_S hS
  have h1 : (open_from_complement_of_irreducible_components X S).ι.ker = Scheme.IdealSheafData.vanishingIdeal Z := by
    apply kernel_equals_vanishing_ideal_when_support_matches
    rw [Scheme.Hom.support_ker, ← h_closure_eq_2]
    congr 1
    exact Scheme.Opens.range_ι _
  have h_claim_7 :
      closure ((f ⁻¹ᵁ open_from_complement_of_irreducible_components X S : X'.Opens) : Set ↥X') = (Z' : Set ↥X') := by
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed (⇑f.base ⁻¹' (⋃₀ S)) := by
      rw [← hZ']; exact Z'.2
    rw [hZ']
    show closure (⇑f.base ⁻¹' ((⋃₀ (irreducibleComponents ↥X \ S))ᶜ))
        = ⇑f.base ⁻¹' (⋃₀ S)
    apply Set.Subset.antisymm
    · exact closure_minimal
        (Set.preimage_mono (complement_of_non_S_irreducible_components_subset_union_S S)) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
    · intro x' hx'
      have hx'' : f.base x' ∈ ⋃₀ S := hx'
      obtain ⟨C, hCS, hfx⟩ := hx''
      have h_max_irred : C ∈ irreducibleComponents ↥X := hS hCS
      obtain ⟨η, hη⟩ :=
        QuasiSober.sober h_max_irred.1 (isClosed_of_mem_irreducibleComponents C h_max_irred)
      have hu_nonzero : η ∈ (⋃₀ (irreducibleComponents ↥X \ S))ᶜ := by
        rintro ⟨D, ⟨generator_mem_pair, h_last_hyp_4⟩, generic_point_support⟩
        have hCD : C ⊆ D := by
          rw [← hη]
          exact (isClosed_of_mem_irreducibleComponents D generator_mem_pair).closure_subset_iff.mpr
            (Set.singleton_subset_iff.mpr generic_point_support)
        have h_irred_poly : D ⊆ C := h_max_irred.2 generator_mem_pair.1 hCD
        exact h_last_hyp_4 (Set.Subset.antisymm hCD h_irred_poly ▸ hCS)
      have hspec : η ⤳ f.base x' := by
        rw [specializes_iff_mem_closure, hη]
        exact hfx
      obtain ⟨y', h_lift_exists_6, h_flat_comap⟩ := AlgebraicGeometry.Flat.generalizingMap f hspec
      have h_base_not_in_comp : f.base y' ∈ ((⋃₀ (irreducibleComponents ↥X \ S))ᶜ) := by
        rw [h_flat_comap]; exact hu_nonzero
      have h_preimage_mem : y' ∈ (⇑f.base ⁻¹' ((⋃₀ (irreducibleComponents ↥X \ S))ᶜ)) := h_base_not_in_comp
      exact closure_mono (Set.singleton_subset_iff.mpr h_preimage_mem)
        (specializes_iff_mem_closure.mp h_lift_exists_6)
  have h2 : (f ⁻¹ᵁ open_from_complement_of_irreducible_components X S).ι.ker = Scheme.IdealSheafData.vanishingIdeal Z' := by
    apply kernel_equals_vanishing_ideal_when_support_matches
    rw [Scheme.Hom.support_ker, ← h_claim_7]
    congr 1
    exact Scheme.Opens.range_ι _
  have hpb := isPullback_morphismRestrict f (open_from_complement_of_irreducible_components X S)
  have h4 := pullback_ker_comap_eq hpb
  rw [← h1, ← h2, h4]

end ideal_sheaf_smooth_resolution
