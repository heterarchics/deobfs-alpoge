import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.scheme_ideal_coprod
import Background.blowup_complement_iso
import Background.blowup_factorization
import Background.ideal_sheaf_comap_support
import Background.ideal_order_maximal_power
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

theorem retraction_maximal_ideal_le {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (f : R →+* S) (g : S →+* R) (hgf : g.comp f = RingHom.id R) :
    Ideal.map f (IsLocalRing.maximalIdeal R) ≤ IsLocalRing.maximalIdeal S := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  apply hx
  have h3 : g (f x) = x := by
    rw [← RingHom.comp_apply, hgf, RingHom.id_apply]
  have h2 := hu.map g
  rwa [h3] at h2

theorem iso_invariant_ideal_sheaf_smooth_resolution {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (f : R →+* S) (g : S →+* R)
    (hgf : g.comp f = RingHom.id R) (hfg : f.comp g = RingHom.id S) (I : Ideal R) :
    ideal_order (Ideal.map f I) = ideal_order I := by
  have hf := retraction_maximal_ideal_le f g hgf
  have hg := retraction_maximal_ideal_le g f hfg
  have h1 := ideal_order_map_le f hf I
  have h3 := ideal_order_map_le g hg (Ideal.map f I)
  rw [Ideal.map_map, hgf, Ideal.map_id] at h3
  exact le_antisymm h3 h1

theorem stalk_iso_comap_ideal_sheaf {X Y : Scheme.{u}} (f : X ⟶ Y) (J : Y.IdealSheafData)
    (x : X) [IsIso (f.stalkMap x)] :
    ideal_sheaf_order (J.comap f) x = ideal_sheaf_order J (f.base x) := by
  have hgf : ((inv (f.stalkMap x)).hom).comp ((f.stalkMap x).hom) = RingHom.id _ := by
    have h := congrArg CommRingCat.Hom.hom (IsIso.hom_inv_id (f.stalkMap x))
    rwa [CommRingCat.hom_comp, CommRingCat.hom_id] at h
  have hfg : ((f.stalkMap x).hom).comp ((inv (f.stalkMap x)).hom) = RingHom.id _ := by
    have h := congrArg CommRingCat.Hom.hom (IsIso.inv_hom_id (f.stalkMap x))
    rwa [CommRingCat.hom_comp, CommRingCat.hom_id] at h
  simp only [ideal_sheaf_order_def]
  rw [ideal_sheaf_comap_stalk_eq]
  exact iso_invariant_ideal_sheaf_smooth_resolution _ _ hgf hfg _

theorem stalk_iso_outside_ideal_support {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (h : normalized_blowup π Z) (x : X₁) (hx : π.base x ∉ Z.support) :
    IsIso (π.stalkMap x) := by
  have h1 := h.restrict_embedding_to_smaller_subalgebra Z.support.compl
  rw [comap_support_compl_is_top Z] at h1
  have hiso : IsIso (π ∣_ Z.support.compl) := h1.is_iso_of_top_admissible
  have open_immersion_iso : IsOpenImmersion (π ∣_ Z.support.compl) := IsOpenImmersion.of_isIso _
  have hxV : x ∈ π ⁻¹ᵁ Z.support.compl := hx
  let y : ↥((π ⁻¹ᵁ Z.support.compl).toScheme) := ⟨x, hxV⟩
  have pfaffian_as_determinant_of_submatrix : IsIso ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).stalkMap y) := inferInstance
  have h_open_immersion_4 : IsOpenImmersion
      ((π ∣_ Z.support.compl) ≫ Scheme.Opens.ι Z.support.compl) := inferInstance
  have hB : IsIso (((π ∣_ Z.support.compl) ≫ Scheme.Opens.ι Z.support.compl).stalkMap y) :=
    inferInstance
  have hcomp : Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl) ≫ π
      = (π ∣_ Z.support.compl) ≫ Scheme.Opens.ι Z.support.compl :=
    (morphismRestrict_ι π Z.support.compl).symm
  have hA : IsIso ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl) ≫ π).stalkMap y) := by
    rw [hcomp]
    exact hB
  have e2 : (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl) ≫ π).stalkMap y
      = π.stalkMap ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).base y)
        ≫ (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).stalkMap y := Scheme.Hom.stalkMap_comp _ _ _
  have hC : IsIso (π.stalkMap ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).base y)
      ≫ (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).stalkMap y) := by
    rw [e2] at hA
    exact hA
  have hr : π.stalkMap ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).base y)
      = (π.stalkMap ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).base y)
          ≫ (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).stalkMap y)
        ≫ inv ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).stalkMap y) := by
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hfin : IsIso (π.stalkMap ((Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).base y)) := by
    rw [hr]
    infer_instance
  exact hfin

namespace nonvanishing_locus_pullback

theorem nonvanishing_locus_pullback_subset {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (hπ : normalized_blowup π Z) (A : X.IdealSheafData) (A₁ : X₁.IdealSheafData)
    (μ : ℕ) (hA : ideal_sheaf_data_comap π Z ^ μ * A₁ = A.comap π)
    (morphism_evaluation_at_points : (Z.support : Set ↥X) ⊆ ideal_sheaf_vanishing_set A μ) :
    ideal_sheaf_vanishing_set A₁ μ ⊆ (⇑π.base) ⁻¹' ideal_sheaf_vanishing_set A μ := by
  intro x hx
  by_cases h_is_integral_17 : π.base x ∈ Z.support
  · exact morphism_evaluation_at_points h_is_integral_17
  · have := stalk_iso_outside_ideal_support π Z hπ x h_is_integral_17
    have hle : stalk_ideal (A.comap π) x ≤ stalk_ideal A₁ x := by
      rw [← hA, stalk_map_mul]
      exact le_trans Ideal.mul_le_inf inf_le_right
    have h2 : ideal_sheaf_order A₁ x ≤ ideal_sheaf_order (A.comap π) x := ideal_order_antitone_ideal_sheaf_smooth_resolution_2 hle
    have h3 : ideal_sheaf_order (A.comap π) x = ideal_sheaf_order A (π.base x) :=
      stalk_iso_comap_ideal_sheaf π A x
    show (μ : ℕ∞) ≤ ideal_sheaf_order A (π.base x)
    calc (μ : ℕ∞) ≤ ideal_sheaf_order A₁ x := hx
      _ ≤ ideal_sheaf_order (A.comap π) x := h2
      _ = ideal_sheaf_order A (π.base x) := h3

end nonvanishing_locus_pullback

end ideal_sheaf_smooth_resolution
