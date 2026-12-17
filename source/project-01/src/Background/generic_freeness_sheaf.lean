import Mathlib
import Background.blowup_complement_iso
import Background.scheme_ideal_support
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.comap_subscheme_isomorphism
import Background.diagram_sequence_construction
import Background.scheme_tower_projection
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

def generic_freeness_condition_ideal_sheaf_smooth_resolution : Prop :=
  ∀ (X : Scheme.{u}) (D : X.IdealSheafData), locally_principal_ideal D →
    ∀ C ∈ irreducibleComponents (X : Type u), ¬ C ⊆ (D.support : Set (X : Type u))

theorem generic_freeness_condition_holds : generic_freeness_condition_ideal_sheaf_smooth_resolution.{u} :=
  fun _ _ hD _ hC => hD.irreducible_component_not_in_support hC

theorem ideal_sheaf_property_preserved_under_iso {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData)
    (h : gen_generic_preservation I) : gen_generic_preservation (I.comap f.hom) :=
  comap_subscheme_iso.property_invariant_under_iso_comap f I h

private theorem preirreducible_intersection_open {α : Type u} [TopologicalSpace α] {T U : Set α}
    (hT : IsPreirreducible T) (hU : IsOpen U) : IsPreirreducible (T ∩ U) := by
  intro V W hV hW h_cover_10 term_gsofvq
  obtain ⟨a, h_witness_104, vars_subset_v⟩ := h_cover_10
  obtain ⟨b, h_b_exists_2, h_presheaf_map_2⟩ := term_gsofvq
  obtain ⟨x, h_prod_ne_zero, hx1, hx2⟩ :=
    hT (V ∩ U) (W ∩ U) (hV.inter hU) (hW.inter hU)
      ⟨a, h_witness_104.1, vars_subset_v, h_witness_104.2⟩ ⟨b, h_b_exists_2.1, h_presheaf_map_2, h_b_exists_2.2⟩
  exact ⟨x, ⟨h_prod_ne_zero, hx1.2⟩, hx1.1, hx2.1⟩

private theorem preirreducible_preimage_subtype {α : Type u} [TopologicalSpace α] {U V : Set α}
    (hVU : V ⊆ U) (hV : IsPreirreducible V) :
    IsPreirreducible ((Subtype.val : U → α) ⁻¹' V) := by
  intro O₁ O₂ h_gaussian_2 h_open_embedding h₁ h₂
  obtain ⟨G₁, hG₁, rfl⟩ := isOpen_induced_iff.mp h_gaussian_2
  obtain ⟨G₂, hG₂, rfl⟩ := isOpen_induced_iff.mp h_open_embedding
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨x, hxV, hx1, hx2⟩ := hV G₁ G₂ hG₁ hG₂ ⟨a.1, ha.1, ha.2⟩ ⟨b.1, hb.1, hb.2⟩
  exact ⟨⟨x, hVU hxV⟩, hxV, hx1, hx2⟩

private theorem irreducible_component_maps_into_closed {α : Type u} {β : Type u}
    [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) (hf : Continuous f) (Uc : Set β) (hUc : IsOpen Uc)
    (g : ↥Uc → α) (alg_elem_in_bot_over_alg_closed : Continuous g) (hgf : ∀ y, f (g y) = (y : β))
    (hgs : ∀ x, f x ∈ Uc → ∃ y, g y = x)
    (C : Set α) (hC : C ∈ irreducibleComponents α) (x₀ : α) (hx₀ : x₀ ∈ C) (hx0_in_u : f x₀ ∈ Uc)
    (K : Set β) (hK : IsClosed K) (hCK : C ⊆ f ⁻¹' K) :
    ∃ T ∈ irreducibleComponents β, T ⊆ K := by
  have irreducible_map : IsIrreducible C := hC.1
  have h_preimage_open : IsOpen (f ⁻¹' Uc) := hUc.preimage hf
  have term_gsofvq : (C ∩ f ⁻¹' Uc).Nonempty := ⟨x₀, hx₀, hx0_in_u⟩
  have h_w : IsIrreducible (C ∩ f ⁻¹' Uc) :=
    ⟨term_gsofvq, preirreducible_intersection_open irreducible_map.2 h_preimage_open⟩
  have h_irreducible_3 : IsIrreducible (f '' (C ∩ f ⁻¹' Uc)) := h_w.image f hf.continuousOn
  obtain ⟨T, hT, sub_mem_span⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ h_irreducible_3
  have h_irred_component_2 : IsIrreducible T := hT.1
  have h_mem_iunion_3 : f x₀ ∈ T := sub_mem_span ⟨x₀, ⟨hx₀, hx0_in_u⟩, rfl⟩
  have nonempty_set : (T ∩ Uc).Nonempty := ⟨f x₀, h_mem_iunion_3, hx0_in_u⟩
  have h_irreducible_7 : IsIrreducible (T ∩ Uc) := ⟨nonempty_set, preirreducible_intersection_open h_irred_component_2.2 hUc⟩
  have hpre : IsIrreducible ((Subtype.val : ↥Uc → β) ⁻¹' (T ∩ Uc)) :=
    ⟨⟨⟨f x₀, hx0_in_u⟩, h_mem_iunion_3, hx0_in_u⟩, preirreducible_preimage_subtype (fun y hy => hy.2) h_irreducible_7.2⟩
  have prime_spec : f ⁻¹' (T ∩ Uc) = g '' ((Subtype.val : ↥Uc → β) ⁻¹' (T ∩ Uc)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hgs x hx.2
      refine ⟨y, ?_, hy⟩
      have h3 : f (g y) = (y : β) := hgf y
      rw [hy] at h3
      show (y : β) ∈ T ∩ Uc
      rw [← h3]
      exact hx
    · rintro ⟨y, hy, rfl⟩
      show f (g y) ∈ T ∩ Uc
      rw [hgf y]
      exact hy
  have h_irreducible_2 : IsIrreducible (f ⁻¹' (T ∩ Uc)) := by
    rw [prime_spec]
    exact hpre.image g alg_elem_in_bot_over_alg_closed.continuousOn
  have hWV : C ∩ f ⁻¹' Uc ⊆ f ⁻¹' (T ∩ Uc) := fun x hx => ⟨sub_mem_span ⟨x, hx, rfl⟩, hx.2⟩
  have h_is_closed_9 : C ⊆ closure (C ∩ f ⁻¹' Uc) :=
    subset_closure_inter_of_isPreirreducible_of_isOpen irreducible_map.2 h_preimage_open term_gsofvq
  have h_module : f ⁻¹' (T ∩ Uc) ⊆ C :=
    subset_closure.trans (hC.2 h_irreducible_2.closure (h_is_closed_9.trans (closure_mono hWV)))
  have hVW : f ⁻¹' (T ∩ Uc) ⊆ C ∩ f ⁻¹' Uc := fun x hx => ⟨h_module hx, hx.2⟩
  have t_intersect_subset : T ∩ Uc ⊆ K := by
    intro y hy
    have hx : g ⟨y, hy.2⟩ ∈ C ∩ f ⁻¹' Uc := by
      refine hVW ?_
      show f (g ⟨y, hy.2⟩) ∈ T ∩ Uc
      rw [hgf ⟨y, hy.2⟩]
      exact hy
    have h5 : f (g ⟨y, hy.2⟩) ∈ K := hCK hx.1
    rw [hgf ⟨y, hy.2⟩] at h5
    exact h5
  refine ⟨T, hT, ?_⟩
  have hd : T ⊆ closure (T ∩ Uc) :=
    subset_closure_inter_of_isPreirreducible_of_isOpen h_irred_component_2.2 hUc nonempty_set
  exact hd.trans (closure_minimal t_intersect_subset hK)

private theorem comap_ideal_support_eq_preimage {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    ((I.comap f).support : Set ↥X) = ⇑f.base ⁻¹' (I.support : Set ↥Y) := by
  ext x
  simp [Scheme.IdealSheafData.support_comap]

private theorem section_exists_over_complement_of_support {X X' : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (hπ : normalized_blowup π Z) :
    ∃ g : ↥(((Z.support : Set ↥X))ᶜ) → ↥X', Continuous g ∧
      (∀ y, ⇑π.base (g y) = (y : ↥X)) ∧
      (∀ x : ↥X', ⇑π.base x ∈ ((Z.support : Set ↥X))ᶜ → ∃ y, g y = x) := by
  have := normalized_blowup_is_isomorphism_on_complement X X' π Z hπ
  have h_inv_base_hom_comp : ∀ (A B : Scheme.{u}) (f : A ≅ B) (z : ↥B), f.hom.base (f.inv.base z) = z := by
    intro A B f z
    simp
  have h_iso_inv_hom : ∀ (A B : Scheme.{u}) (f : A ≅ B) (z : ↥A), f.inv.base (f.hom.base z) = z := by
    intro A B f z
    simp
  let e := asIso (π ∣_ Z.support.compl)
  have hmem : ∀ y : ↥(((Z.support : Set ↥X))ᶜ), (y : ↥X) ∈ Z.support.compl := fun y => y.2
  have hcont : Continuous (⇑e.inv.base) := e.inv.continuous
  refine ⟨fun y => (e.inv.base ⟨(y : ↥X), hmem y⟩).1, ?_, ?_, ?_⟩
  · exact continuous_subtype_val.comp
      (hcont.comp (continuous_subtype_val.subtype_mk hmem))
  · intro y
    have h1 : e.hom.base (e.inv.base ⟨(y : ↥X), hmem y⟩) = ⟨(y : ↥X), hmem y⟩ :=
      h_inv_base_hom_comp _ _ e _
    have h2 := morphismRestrict_base_coe π Z.support.compl (e.inv.base ⟨(y : ↥X), hmem y⟩)
    show ⇑π.base (e.inv.base ⟨(y : ↥X), hmem y⟩).1 = (y : ↥X)
    rw [← h2]
    exact congrArg Subtype.val h1
  · intro x hx
    have hx' : x ∈ π ⁻¹ᵁ Z.support.compl := hx
    refine ⟨⟨⇑π.base x, hx⟩, ?_⟩
    have hb : e.hom.base (⟨x, hx'⟩ : ↥(π ⁻¹ᵁ Z.support.compl).toScheme)
        = ⟨⇑π.base x, hmem ⟨⇑π.base x, hx⟩⟩ :=
      Subtype.ext (morphismRestrict_base_coe π Z.support.compl ⟨x, hx'⟩)
    have hc : e.inv.base (e.hom.base (⟨x, hx'⟩ : ↥(π ⁻¹ᵁ Z.support.compl).toScheme))
        = ⟨x, hx'⟩ := h_iso_inv_hom _ _ e _
    rw [hb] at hc
    exact congrArg Subtype.val hc

theorem ideal_property_under_comap_power (h_locally_principal_4 : generic_freeness_condition_ideal_sheaf_smooth_resolution.{u})
    {X X' : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData) (hπ : normalized_blowup π Z) (m : ℕ)
    (I : X.IdealSheafData) (I' : X'.IdealSheafData)
    (pred_trace : (Z.comap π) ^ m * I' = I.comap π)
    (hI : gen_generic_preservation I) : gen_generic_preservation I' := by
  rw [ideal_sheaf_avoids_irreducible_components_iff] at hI ⊢
  intro C hC hsub
  have h_ball_subset_4 : C ⊆ ((I.comap π).support : Set ↥X') := by
    intro x hx
    have h1 : stalk_ideal I' x ≠ ⊤ := (mem_support_iff_stalk_ne_top I' x).mp (hsub hx)
    refine (mem_support_iff_stalk_ne_top (I.comap π) x).mpr ?_
    rw [← pred_trace, stalk_map_mul]
    intro hcon
    have hle : stalk_ideal ((Z.comap π) ^ m) x * stalk_ideal I' x ≤ stalk_ideal I' x :=
      le_trans Ideal.mul_le_inf inf_le_right
    rw [hcon] at hle
    exact h1 (top_le_iff.mp hle)
  obtain ⟨x₀, h_not_subset_witness, not_subset_witness⟩ := Set.not_subset.mp (h_locally_principal_4 X' (Z.comap π) hπ.1 C hC)
  have hx0_in_u : ⇑π.base x₀ ∈ ((Z.support : Set ↥X))ᶜ := by
    intro hmem
    refine not_subset_witness ?_
    rw [comap_ideal_support_eq_preimage π Z]
    exact hmem
  have hCK : C ⊆ ⇑π.base ⁻¹' ((I.support : Set ↥X)) := by
    rw [← comap_ideal_support_eq_preimage π I]
    exact h_ball_subset_4
  obtain ⟨g, alg_elem_in_bot_over_alg_closed, hgf, hgs⟩ := section_exists_over_complement_of_support π Z hπ
  obtain ⟨T, t_membership, hTK⟩ :=
    irreducible_component_maps_into_closed (⇑π.base) π.continuous (((Z.support : Set ↥X))ᶜ)
      (Z.support.2.isOpen_compl) g alg_elem_in_bot_over_alg_closed hgf hgs C hC x₀ h_not_subset_witness hx0_in_u
      ((I.support : Set ↥X)) I.support.2 hCK
  exact hI T t_membership hTK

namespace tower_with_ideal_data

theorem ideal_property_2 (h_locally_principal_4 : generic_freeness_condition_ideal_sheaf_smooth_resolution.{u})
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (s : T.ultrafilter_limit_homomorphism) :
    ∀ t : ℕ, t ≤ s.toblowup_sequence.length → gen_generic_preservation (s.ideal t) := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [s.derivation_closed_ideal_is_zero]
    exact ideal_sheaf_property_preserved_under_iso s.toblowup_sequence.isoZero T.ideal hT.generic_preservation_2
  | succ n ih =>
    intro hn
    have hlt : n < s.toblowup_sequence.length := hn
    refine ideal_property_under_comap_power h_locally_principal_4 (s.toblowup_sequence.blowup_sequence_step n)
      (s.toblowup_sequence.center n) (s.toblowup_sequence.cosimplicial_object_succ_center_commutative n hlt) T.mult
      (s.ideal n) (s.ideal (n + 1)) ?_ (ih (Nat.le_of_lt hlt))
    have he : ideal_sheaf_data_comap (s.toblowup_sequence.blowup_sequence_step n) (s.toblowup_sequence.center n)
        = (s.toblowup_sequence.center n).comap (s.toblowup_sequence.blowup_sequence_step n) := s.next_ideal_eq_comap n
    rw [← he]
    exact s.tower_index_bound n hlt

theorem tower_component_proper_subscheme_condition (h_locally_principal_4 : generic_freeness_condition_ideal_sheaf_smooth_resolution.{u})
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (s : T.ultrafilter_limit_homomorphism) :
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition := by
  intro i hi W hW hsub
  have hlt : i < s.toblowup_sequence.length := hi
  have hnz := ideal_property_2 h_locally_principal_4 hT s i (Nat.le_of_lt hlt)
  rw [ideal_sheaf_avoids_irreducible_components_iff] at hnz
  refine hnz W hW (hsub.trans ?_)
  intro x hx
  have h2 : x ∈ ideal_sheaf_vanishing_set (s.ideal i) T.mult := s.h_tower_cond i hlt hx
  exact (ideal_sheaf_vanishing_one_iff_support (s.ideal i) x).mp
    (ideal_sheaf_vanishing_antitone (s.ideal i) hT.one_le_mult h2)

end tower_with_ideal_data

end ideal_sheaf_smooth_resolution

end
