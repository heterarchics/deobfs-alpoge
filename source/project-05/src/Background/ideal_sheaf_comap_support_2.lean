import Mathlib
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

def complement_support_open {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData) : X₁.Opens :=
  (Z.comap π).support.compl

theorem complement_support_open_unfold {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    complement_support_open π Z = (Z.comap π).support.compl := rfl

theorem complement_support_open_as_set {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    ((complement_support_open π Z : X₁.Opens) : Set X₁) = ((Z.comap π).support : Set X₁)ᶜ := rfl

theorem comap_agree_on_complement_support {X X₁ : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    (ideal_sheaf_data_ker_of_morphism π Z D).comap (Scheme.Opens.ι (complement_support_open π Z)) =
      (D.comap π).comap (Scheme.Opens.ι (complement_support_open π Z)) := by
  have quasi_compact_7 : QuasiCompact (Scheme.Opens.ι (complement_support_open π Z)) := inferInstance
  have integral_valued_implies_bounded_denominator : QuasiCompact
      (((D.comap π).comap (Scheme.Opens.ι (complement_support_open π Z))).subschemeι) := inferInstance
  have norm_inv_two_rat_le_one : QuasiCompact
      ((((D.comap π).comap (Scheme.Opens.ι (complement_support_open π Z))).subschemeι) ≫
        Scheme.Opens.ι (complement_support_open π Z)) := inferInstance
  have h1 : ideal_sheaf_data_ker_of_morphism π Z D =
      ((((D.comap π).comap (Scheme.Opens.ι (complement_support_open π Z))).subschemeι) ≫
        Scheme.Opens.ι (complement_support_open π Z)).ker :=
    kernel_preimage_compose_eq (D.comap π) (complement_support_open π Z)
  rw [h1]
  exact ker_comap_subscheme_open_immersion
    ((D.comap π).comap (Scheme.Opens.ι (complement_support_open π Z)))
    (Scheme.Opens.ι (complement_support_open π Z))

theorem comap_agree_on_subsupport_range {X X₁ B : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (g : B ⟶ X₁)
    (hg : Set.range ⇑g.base ⊆ ((complement_support_open π Z : X₁.Opens) : Set X₁)) :
    (ideal_sheaf_data_ker_of_morphism π Z D).comap g = (D.comap π).comap g := by
  have hrange : Set.range ⇑g.base ⊆
      Set.range ⇑(Scheme.Opens.ι (complement_support_open π Z)).base := by
    rw [Scheme.Opens.range_ι]
    exact hg
  have hfac := IsOpenImmersion.lift_fac (Scheme.Opens.ι (complement_support_open π Z)) g hrange
  rw [← hfac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
    comap_agree_on_complement_support]

theorem comap_agree_on_subsupport_open {X X₁ : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (U : X₁.Opens) (hU : U ≤ complement_support_open π Z) :
    (ideal_sheaf_data_ker_of_morphism π Z D).comap (Scheme.Opens.ι U) =
      (D.comap π).comap (Scheme.Opens.ι U) := by
  refine comap_agree_on_subsupport_range π Z D (Scheme.Opens.ι U) ?_
  rw [Scheme.Opens.range_ι]
  exact hU

theorem ideal_sheaf_data_comap_on_disjoint_open {X X₁ : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (U : X₁.Opens)
    (hU : Disjoint (U : Set X₁) (((Z.comap π).support : Set X₁))) :
    (ideal_sheaf_data_ker_of_morphism π Z D).comap (Scheme.Opens.ι U) =
      (D.comap π).comap (Scheme.Opens.ι U) := by
  refine comap_agree_on_subsupport_open π Z D U ?_
  intro x hx
  have hx' : x ∉ ((Z.comap π).support : Set X₁) := Set.disjoint_left.mp hU hx
  exact hx'

theorem ideal_sheaf_data_comap_eq_when_support_trivial {X X₁ B : Scheme.{u}} [IsNoetherian X₁]
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (g : B ⟶ X₁)
    (hg : (Z.comap π).comap g = ⊤) :
    (ideal_sheaf_data_ker_of_morphism π Z D).comap g = (D.comap π).comap g := by
  have hsupp : ((((Z.comap π).comap g).support : Closeds B) : Set B)
      = ⇑g.base ⁻¹' (((Z.comap π).support : Closeds X₁) : Set X₁) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hempty : ⇑g.base ⁻¹' (((Z.comap π).support : Closeds X₁) : Set X₁) = ∅ := by
    rw [← hsupp, hg]
    simp
  have hbase : ∀ b : B, ⇑g.base b ∈ ((complement_support_open π Z : X₁.Opens) : Set X₁) := by
    intro b
    rw [complement_support_open_as_set]
    simp only [Set.mem_compl_iff]
    intro hmem
    have hb : b ∈ ⇑g.base ⁻¹' (((Z.comap π).support : Closeds X₁) : Set X₁) := hmem
    rw [hempty] at hb
    simp at hb
  have hrange : Set.range ⇑g.base ⊆
      Set.range ⇑(Scheme.Opens.ι (complement_support_open π Z)).base := by
    rintro x ⟨b, rfl⟩
    have h0 : ⇑g.base b ∈ ((complement_support_open π Z : X₁.Opens) : Set X₁) := hbase b
    simpa [Scheme.Opens.range_ι] using h0
  have hfac := IsOpenImmersion.lift_fac (Scheme.Opens.ι (complement_support_open π Z)) g hrange
  rw [← hfac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
    comap_agree_on_complement_support]

end ideal_sheaf_smooth_resolution
