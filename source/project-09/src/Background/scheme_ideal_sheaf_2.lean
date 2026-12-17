import Mathlib
import Background.ideal_sheaf_pullback
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace ideal_sheaf_smooth_resolution

theorem ring_iso_preserves_nonzero_divisors {A B : CommRingCat.{u}} (e : A ≅ B) {x : A}
    (hx : x ∈ nonZeroDivisors A) : e.hom.hom x ∈ nonZeroDivisors B := by
  obtain ⟨hx1, hx2⟩ := mem_nonZeroDivisors_iff.mp hx
  have h2 : ∀ z : A, e.inv.hom (e.hom.hom z) = z := by
    intro z
    simp
  have h3 : ∀ y : B, e.hom.hom (e.inv.hom y) = y := by
    intro y
    simp
  have key : ∀ y : B, e.hom.hom x * y = 0 → y = 0 := by
    intro y hy
    have h1 : e.inv.hom (e.hom.hom x * y) = 0 := by rw [hy, map_zero]
    rw [map_mul, h2 x] at h1
    have h4 := hx1 _ h1
    rw [← h3 y, h4, map_zero]
  rw [mem_nonZeroDivisors_iff]
  refine ⟨key, fun y hy => key y ?_⟩
  rw [mul_comm]
  exact hy

private theorem exists_affine_open_contained (X : Scheme.{u}) (x : X) (W : X.Opens) (hx : x ∈ W) :
    ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧ (U : X.Opens) ≤ W := by
  obtain ⟨V, hV, hxV, hVW⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  exact ⟨⟨V, hV⟩, hxV, hVW⟩

private theorem identity_appLE_is_identity {Z : Scheme.{u}} (g : Z ⟶ Z) (hg : g = 𝟙 Z) (U : Z.Opens)
    (h : U ≤ g ⁻¹ᵁ U) : g.appLE U U h = 𝟙 _ := by
  subst hg
  simp [Scheme.Hom.appLE]
  exact (Category.id_comp _).trans (Z.presheaf.map_id _)

private theorem iso_preimage_containment {A B : Scheme.{u}} (e : A ≅ B) (U : B.Opens) :
    U ≤ e.inv ⁻¹ᵁ (e.hom ⁻¹ᵁ U) := by
  intro y hy
  show e.hom.base (e.inv.base y) ∈ U
  have hb : e.hom.base (e.inv.base y) = y := by simp
  rw [hb]
  exact hy

private noncomputable def scheme_iso_section_iso {A B : Scheme.{u}} (e : A ≅ B) (U : B.Opens) :
    Γ(B, U) ≅ Γ(A, e.hom ⁻¹ᵁ U) where
  hom := e.hom.appLE U (e.hom ⁻¹ᵁ U) le_rfl
  inv := e.inv.appLE (e.hom ⁻¹ᵁ U) U (iso_preimage_containment e U)
  hom_inv_id := by
    rw [Scheme.Hom.appLE_comp_appLE]
    exact identity_appLE_is_identity _ e.inv_hom_id U _
  inv_hom_id := by
    rw [Scheme.Hom.appLE_comp_appLE]
    exact identity_appLE_is_identity _ e.hom_inv_id _ _

private theorem ideal_sheaf_data_comap_identity_preserves_property {X : Scheme.{u}} {I : X.IdealSheafData}
    (hI : locally_principal_ideal I) : locally_principal_ideal (I.comap (𝟙 X)) := by
  intro x
  obtain ⟨U, f, hxU, hf, h_remainder_8⟩ := hI x
  refine ⟨U, f, hxU, hf, ?_⟩
  rw [Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict I (𝟙 X) U U le_rfl,
    identity_appLE_is_identity (𝟙 X) rfl (U : X.Opens) le_rfl, h_remainder_8]
  simp

theorem top_ideal_sheaf_satisfies_property (X : Scheme.{u}) :
    locally_principal_ideal (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨U, hxU, -⟩ := exists_affine_open_contained X x ⊤ trivial
  refine ⟨U, 1, hxU, one_mem _, ?_⟩
  simp

theorem top_comap_satisfies_property {X X' : Scheme.{u}} (f : X' ⟶ X) :
    locally_principal_ideal ((⊤ : X.IdealSheafData).comap f) := by
  intro x
  obtain ⟨U, hU, -⟩ := exists_affine_open_contained X (f.base x) ⊤ trivial
  obtain ⟨V, hV, hVU⟩ := exists_affine_open_contained X' x (f ⁻¹ᵁ (U : X.Opens)) hU
  refine ⟨V, 1, hV, one_mem _, ?_⟩
  have h1 : ((⊤ : X.IdealSheafData).ideal U) = ⊤ := by simp
  rw [Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict (⊤ : X.IdealSheafData) f U V hVU, h1,
    Ideal.map_top, Ideal.span_singleton_one]

theorem locally_principal_ideal.preserved_under_iso_comap {X' X'' : Scheme.{u}} {J : X'.IdealSheafData}
    (left_kernel_of_one_minus_eps : locally_principal_ideal J) (e : X'' ≅ X') :
    locally_principal_ideal (J.comap e.hom) := by
  intro x
  obtain ⟨U, f, hxU, hf, h_encard_le⟩ := left_kernel_of_one_minus_eps (e.hom.base x)
  refine ⟨⟨e.hom ⁻¹ᵁ (U : X'.Opens), IsAffineOpen.preimage_of_isIso U.2 e.hom⟩,
    (e.hom.appLE (U : X'.Opens) (e.hom ⁻¹ᵁ (U : X'.Opens)) le_rfl).hom f, hxU, ?_, ?_⟩
  · exact ideal_sheaf_smooth_resolution.ring_iso_preserves_nonzero_divisors (scheme_iso_section_iso e (U : X'.Opens)) hf
  · rw [Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict J e.hom U
      ⟨e.hom ⁻¹ᵁ (U : X'.Opens), IsAffineOpen.preimage_of_isIso U.2 e.hom⟩ le_rfl, h_encard_le,
      Ideal.map_span, Set.image_singleton]

theorem normalized_blowup.implies_comap {X X' : Scheme.{u}} {π : X' ⟶ X}
    {I : X.IdealSheafData} (h : normalized_blowup π I) : locally_principal_ideal (I.comap π) :=
  h.1

theorem normalized_blowup.unique_lifting_under {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : normalized_blowup π I) (W : Scheme.{u}) (g : W ⟶ X) (hg : locally_principal_ideal (I.comap g)) :
    ∃! k : W ⟶ X', k ≫ π = g :=
  h.2 W g hg

theorem normalized_blowup.lifting_uniqueness_ideal_sheaf_smooth_resolution {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : normalized_blowup π I) {W : Scheme.{u}} {g : W ⟶ X} (hg : locally_principal_ideal (I.comap g))
    {a b : W ⟶ X'} (ha : a ≫ π = g) (hb : b ≫ π = g) : a = b :=
  (h.2 W g hg).unique ha hb

theorem normalized_blowup.implies_isomorphism {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : normalized_blowup π I) (hI : locally_principal_ideal I) : IsIso π := by
  obtain ⟨s, hs, -⟩ := h.2 X (𝟙 X) (ideal_sheaf_data_comap_identity_preserves_property hI)
  refine ⟨⟨s, ?_, hs⟩⟩
  exact h.lifting_uniqueness_ideal_sheaf_smooth_resolution h.1 (by rw [Category.assoc, hs, Category.comp_id]) (Category.id_comp π)

theorem normalized_blowup.is_iso_of_top_admissible {X X' : Scheme.{u}} {π : X' ⟶ X}
    (h : normalized_blowup π (⊤ : X.IdealSheafData)) : IsIso π :=
  h.implies_isomorphism (top_ideal_sheaf_satisfies_property X)

theorem identity_admissible_for_valid_ideal {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : locally_principal_ideal I) : normalized_blowup (𝟙 X) I := by
  constructor
  · rwa [Scheme.IdealSheafData.comap_id]
  · intro W g _
    refine ⟨g, Category.comp_id g, ?_⟩
    intro y hy
    rw [← hy, Category.comp_id]

theorem normalized_blowup.admissible_map_uniqueness {X X₁ X₂ : Scheme.{u}} {π₁ : X₁ ⟶ X} {π₂ : X₂ ⟶ X}
    {I : X.IdealSheafData} (h₁ : normalized_blowup π₁ I) (h₂ : normalized_blowup π₂ I)
    {a b : X₁ ⟶ X₂} (ha : a ≫ π₂ = π₁) (hb : b ≫ π₂ = π₁) : a = b :=
  h₂.lifting_uniqueness_ideal_sheaf_smooth_resolution h₁.1 ha hb

theorem normalized_blowup.admissible_schemes_isomorphic {X X₁ X₂ : Scheme.{u}} {π₁ : X₁ ⟶ X} {π₂ : X₂ ⟶ X}
    {I : X.IdealSheafData} (h₁ : normalized_blowup π₁ I) (h₂ : normalized_blowup π₂ I) :
    ∃ e : X₁ ≅ X₂, e.hom ≫ π₂ = π₁ := by
  obtain ⟨a, ha, -⟩ := h₂.2 X₁ π₁ h₁.1
  obtain ⟨b, hb, -⟩ := h₁.2 X₂ π₂ h₂.1
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · exact h₁.lifting_uniqueness_ideal_sheaf_smooth_resolution h₁.1 (by rw [Category.assoc, hb, ha]) (Category.id_comp π₁)
  · exact h₂.lifting_uniqueness_ideal_sheaf_smooth_resolution h₂.1 (by rw [Category.assoc, ha, hb]) (Category.id_comp π₂)

theorem normalized_blowup.admissible_composed_with_iso {X X' X'' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : normalized_blowup π I) (e : X'' ≅ X') : normalized_blowup (e.hom ≫ π) I := by
  have hcomp : I.comap (e.hom ≫ π) = (I.comap π).comap e.hom := by
    simp [Scheme.IdealSheafData.comap_comp]
  refine ⟨?_, ?_⟩
  · rw [hcomp]
    exact h.1.preserved_under_iso_comap e
  · intro W g hg
    obtain ⟨k, hk, hk'⟩ := h.2 W g hg
    refine ⟨k ≫ e.inv, ?_, ?_⟩
    · show (k ≫ e.inv) ≫ e.hom ≫ π = g
      rw [Category.assoc, ← Category.assoc e.inv e.hom π, e.inv_hom_id, Category.id_comp, hk]
    · intro m hm
      have hm' : m ≫ e.hom ≫ π = g := hm
      have mem_map_witness : m ≫ e.hom = k := hk' _ ((Category.assoc m e.hom π).trans hm')
      rw [← mem_map_witness, Category.assoc, e.hom_inv_id, Category.comp_id]

end ideal_sheaf_smooth_resolution
