import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.blowup_complement_iso
import Background.blowup_factorization
import Background.cosimplicial_transitions
import Background.complement_support_schemes
import Background.irreducible_topology_properties
import Background.noetherian_scheme_chain
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.noetherian_scheme_immersion
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem dense_set_meets_irreducible_component
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
    {V : Set X} (hV : Dense V) {C : Set X} (hC : C ∈ irreducibleComponents X) :
    (C ∩ V).Nonempty := by
  classical
  have hfin : (irreducibleComponents X).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have h_frobenius_2 : (irreducibleComponents X \ {C}).Finite := hfin.subset (fun _ h => h.1)
  have irreducible_map : IsIrreducible C := hC.1
  have h_union_closed : IsClosed (⋃₀ (irreducibleComponents X \ {C})) := by
    rw [Set.sUnion_eq_biUnion]
    exact h_frobenius_2.isClosed_biUnion fun C' hC' => isClosed_of_mem_irreducibleComponents _ hC'.1
  have h_not_subset : ¬ C ⊆ ⋃₀ (irreducibleComponents X \ {C}) := by
    intro hsub
    have h_support_subset_2 : C ⊆ ⋃₀ (↑h_frobenius_2.toFinset : Set (Set X)) := by
      rwa [Set.Finite.coe_toFinset]
    obtain ⟨z, hz, h_shifted_threshold⟩ := isIrreducible_iff_sUnion_isClosed.mp irreducible_map h_frobenius_2.toFinset
      (fun z hz => isClosed_of_mem_irreducibleComponents _ (h_frobenius_2.mem_toFinset.mp hz).1) h_support_subset_2
    have hz' : z ∈ irreducibleComponents X \ {C} := h_frobenius_2.mem_toFinset.mp hz
    have irreducible_z : IsIrreducible z := hz'.1.1
    have hzC : z ⊆ C := hC.2 irreducible_z h_shifted_threshold
    exact hz'.2 (Set.mem_singleton_iff.mpr (Set.Subset.antisymm hzC h_shifted_threshold))
  obtain ⟨x, hxC, hxF⟩ := Set.not_subset.mp h_not_subset
  have h_mem_set_3 : (⋃₀ (irreducibleComponents X \ {C}))ᶜ ⊆ C := by
    intro y hy
    by_contra h_c_exists_2
    have kernel_nonzero : irreducibleComponent y ≠ C := by
      intro h
      apply h_c_exists_2
      rw [← h]
      exact mem_irreducibleComponent
    have hmem : irreducibleComponent y ∈ irreducibleComponents X \ {C} :=
      ⟨irreducibleComponent_mem_irreducibleComponents y,
        fun hmm => kernel_nonzero (Set.mem_singleton_iff.mp hmm)⟩
    exact hy (Set.mem_sUnion.mpr ⟨irreducibleComponent y, hmem, mem_irreducibleComponent⟩)
  obtain ⟨y, hyU, hyV⟩ := mem_closure_iff.mp (hV x) _ h_union_closed.isOpen_compl hxF
  exact ⟨y, h_mem_set_3 hyU, hyV⟩

namespace nash_blowing_up_data

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]

variable (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma)

theorem base_map_is_closed_embedding (i : ℕ) :
    Topology.IsClosedEmbedding ⇑(S.tower_subscheme_inclusion i).base := by
  have hrange : Set.range ⇑(S.tower_subscheme_inclusion i).base
      = ((S.tower_ideal_seq i).support : Set ↥(S.step_three i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  refine ⟨(S.tower_subscheme_inclusion i).isEmbedding, ?_⟩
  rw [hrange]
  exact (S.tower_ideal_seq i).support.2

theorem stage_scheme_is_noetherian
    (hN : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j)) (i : ℕ) (hi : i ≤ S.edge_length) :
    TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i) := by
  have := hN i hi
  exact S.noetherian_space_transfer i inferInstance

theorem generic_point_image_outside_support (i : ℕ) (C : Set ↥(S.tower_subscheme i))
    (hC : C ∈ irreducibleComponents ↥(S.tower_subscheme i)) (hfr : C ∉ S.good_irreducible_components_nash_blowing_up_tower i)
    (η : ↥(S.tower_subscheme i)) (hη : IsGenericPoint η C) :
    (S.tower_subscheme_inclusion i).base η ∉ ((S.center_ideal_data i).support : Set ↥(S.step_three i)) := by
  intro hmem
  have h_eta_cont_diff : closure ({η} : Set ↥(S.tower_subscheme i)) = C := hη
  have hclosed : IsClosed
      (⇑(S.tower_subscheme_inclusion i).base ⁻¹' ((S.center_ideal_data i).support : Set ↥(S.step_three i))) :=
    IsClosed.preimage (S.tower_subscheme_inclusion i).base.hom.continuous ((S.center_ideal_data i).support).2
  have tau_maps_into_o : η ∈ ⇑(S.tower_subscheme_inclusion i).base ⁻¹' ((S.center_ideal_data i).support : Set ↥(S.step_three i)) :=
    hmem
  have hsub : C ⊆ ⇑(S.tower_subscheme_inclusion i).base ⁻¹' ((S.center_ideal_data i).support : Set ↥(S.step_three i)) := by
    rw [← h_eta_cont_diff]
    exact hclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr tau_maps_into_o)
  exact hfr ((S.good_irreducible_components_iff_nash_blowing_up_tower i C).mpr ⟨hC, Set.image_subset_iff.mpr hsub⟩)

theorem next_stage_base_range_characterization [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j)) (i : ℕ) (hi : i < S.edge_length) :
    Set.range ⇑(S.tower_subscheme_inclusion (i + 1)).base =
      closure (⇑(S.tower_map_nash_blowing_up_tower i).base ⁻¹'
        (((S.tower_ideal_seq i).support : Set ↥(S.step_three i)) \
          ((S.center_ideal_data i).support : Set ↥(S.step_three i)))) := by
  have h_norm_bound_16 : AlgebraicGeometry.IsNoetherian (S.step_three (i + 1)) := hN (i + 1) hi
  have hns : TopologicalSpace.NoetherianSpace ↥(S.step_three (i + 1)) := inferInstance
  have hqc := S.quasi_compact_from_noetherian i hns
  have h1 : Set.range ⇑(S.tower_subscheme_inclusion (i + 1)).base
      = ((S.tower_ideal_seq (i + 1)).support : Set ↥(S.step_three (i + 1))) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  rw [h1]
  exact ideal_sheaf_map_support_eq_closure (S.tower_map_nash_blowing_up_tower i) (S.center_ideal_data i) (S.tower_ideal_seq i)

abbrev complement_support_opens (i : ℕ) : (S.step_three i).Opens := (S.center_ideal_data i).support.compl

@[simp] theorem mem_complement_support_opens_iff (i : ℕ) (x : ↥(S.step_three i)) :
    x ∈ S.complement_support_opens i ↔ x ∉ ((S.center_ideal_data i).support : Set ↥(S.step_three i)) := Iff.rfl

theorem base_map_restricted_to_opens_is_iso (i : ℕ) (hi : i < S.edge_length) :
    CategoryTheory.IsIso (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i) := by
  have h : normalized_blowup (S.tower_map_nash_blowing_up_tower i) (S.center_ideal_data i) :=
    S.chain_from_embedding.cosimplicial_object_succ_center_commutative i hi
  have h1 := h.flatness_restrict (S.center_ideal_data i).support.compl
  rw [comap_support_compl_is_top (S.center_ideal_data i)] at h1
  exact h1.is_iso_of_top_admissible

def open_set_from_support_complement (i : ℕ) : (S.tower_subscheme i).Opens :=
  (TopologicalSpace.Opens.map (S.tower_subscheme_inclusion i).base).obj (S.complement_support_opens i)

@[simp] theorem mem_open_set_iff_not_in_support (i : ℕ) (x : ↥(S.tower_subscheme i)) :
    x ∈ S.open_set_from_support_complement i ↔
      (S.tower_subscheme_inclusion i).base x ∉ ((S.center_ideal_data i).support : Set ↥(S.step_three i)) := Iff.rfl

theorem lift_point_through_specialization [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j)) (i : ℕ) (hi : i < S.edge_length)
    (x : ↥(S.tower_subscheme (i + 1)))
    (hx : (S.tower_subscheme_inclusion i).base ((S.subscheme_lift i).base x) ∉
      ((S.center_ideal_data i).support : Set ↥(S.step_three i)))
    (ξ : ↥(S.tower_subscheme i)) (hξ : ξ ⤳ (S.subscheme_lift i).base x) :
    ∃ z : ↥(S.tower_subscheme (i + 1)), z ⤳ x ∧ (S.subscheme_lift i).base z = ξ := by
  classical
  have h_is_iso : CategoryTheory.IsIso (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i) :=
    S.base_map_restricted_to_opens_is_iso i hi
  have neg_v_cont_on : Continuous ⇑(S.tower_subscheme_inclusion i).base := (S.tower_subscheme_inclusion i).base.hom.continuous
  have opens_map_continuous : Continuous ⇑(Scheme.Opens.ι (S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i)).base :=
    (Scheme.Opens.ι (S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i)).base.hom.continuous
  have h_continuous_inv : Continuous ⇑(CategoryTheory.inv (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i)).base :=
    (CategoryTheory.inv (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i)).base.hom.continuous
  have hcomm : ∀ w : ↥(S.tower_subscheme (i + 1)),
      (S.tower_subscheme_inclusion i).base ((S.subscheme_lift i).base w)
        = (S.tower_map_nash_blowing_up_tower i).base ((S.tower_subscheme_inclusion (i + 1)).base w) := by
    intro w
    have h2 : (S.subscheme_lift i ≫ S.tower_subscheme_inclusion i).base w
        = (S.tower_subscheme_inclusion (i + 1) ≫ S.tower_map_nash_blowing_up_tower i).base w := by
      rw [S.subscheme_lift_commutes i]
    exact h2
  have h_range_base_2 : Set.range ⇑(S.tower_subscheme_inclusion i).base
      = ((S.tower_ideal_seq i).support : Set ↥(S.step_three i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  have range_eq_pre : Set.range ⇑(S.tower_subscheme_inclusion (i + 1)).base
      = closure (⇑(S.tower_map_nash_blowing_up_tower i).base ⁻¹'
        (((S.tower_ideal_seq i).support : Set ↥(S.step_three i)) \
          ((S.center_ideal_data i).support : Set ↥(S.step_three i)))) :=
    S.next_stage_base_range_characterization hN i hi
  have h_closed_emb : Topology.IsClosedEmbedding ⇑(S.tower_subscheme_inclusion (i + 1)).base :=
    S.base_map_is_closed_embedding (i + 1)
  have h_rewrite_eq : Topology.IsClosedEmbedding ⇑(S.tower_subscheme_inclusion i).base := S.base_map_is_closed_embedding i
  have ball_subset_3 : Set.range ⇑(Scheme.Opens.ι (S.complement_support_opens i)).base
      = ((S.complement_support_opens i : (S.step_three i).Opens) : Set ↥(S.step_three i)) := by
    rw [Scheme.Opens.range_ι]
  have h_rank_plus_one : Set.range ⇑(Scheme.Opens.ι (S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i)).base
      = ((S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i : (S.step_three (i + 1)).Opens) :
          Set ↥(S.step_three (i + 1))) := by
    rw [Scheme.Opens.range_ι]
  have h_injective_11 : Function.Injective ⇑(Scheme.Opens.ι (S.complement_support_opens i)).base :=
    (Scheme.Opens.ι (S.complement_support_opens i)).isEmbedding.injective
  have opens_is_open_map : IsOpenMap ⇑(Scheme.Opens.ι (S.complement_support_opens i)).base := by
    refine (Scheme.Opens.ι (S.complement_support_opens i)).isEmbedding.toIsInducing.isOpenMap ?_
    rw [ball_subset_3]
    exact (S.complement_support_opens i).2
  have forall_complement : ∀ w : ↥((S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i).toScheme),
      (Scheme.Opens.ι (S.complement_support_opens i)).base
          ((S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i).base w)
        = (S.tower_map_nash_blowing_up_tower i).base
          ((Scheme.Opens.ι (S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i)).base w) := by
    intro w
    have h2 : ((S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i) ≫
          Scheme.Opens.ι (S.complement_support_opens i)).base w
        = (Scheme.Opens.ι (S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i) ≫ S.tower_map_nash_blowing_up_tower i).base w := by
      rw [morphismRestrict_ι]
    exact h2
  have complement_support : ∀ y : ↥((S.complement_support_opens i).toScheme),
      (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i).base
          ((CategoryTheory.inv (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i)).base y) = y := by
    intro y
    have h2 : (CategoryTheory.inv (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i) ≫
        (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i)).base y = y := by
      rw [CategoryTheory.IsIso.inv_hom_id]
      simp
    exact h2
  have h_tower_map_nash_blowing : ∀ w : ↥((S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i).toScheme),
      (CategoryTheory.inv (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i)).base
          ((S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i).base w) = w := by
    intro w
    have h2 : ((S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i) ≫
        CategoryTheory.inv (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i)).base w = w := by
      rw [CategoryTheory.IsIso.hom_inv_id]
      simp
    exact h2
  have hK1 : ∀ c : ↥(S.step_three i),
      c ∉ ((S.center_ideal_data i).support : Set ↥(S.step_three i)) →
      ∃ c' : ↥(S.step_three (i + 1)), (S.tower_map_nash_blowing_up_tower i).base c' = c := by
    intro c hc
    have hcU : c ∈ Set.range ⇑(Scheme.Opens.ι (S.complement_support_opens i)).base := by
      rw [ball_subset_3]
      exact hc
    obtain ⟨y, hy⟩ := hcU
    refine ⟨(Scheme.Opens.ι (S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i)).base
      ((CategoryTheory.inv (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i)).base y), ?_⟩
    rw [← forall_complement, complement_support, hy]
  have hK2 : ∀ c' e' : ↥(S.step_three (i + 1)),
      (S.tower_map_nash_blowing_up_tower i).base c' ∉ ((S.center_ideal_data i).support : Set ↥(S.step_three i)) →
      (S.tower_map_nash_blowing_up_tower i).base e' ∉ ((S.center_ideal_data i).support : Set ↥(S.step_three i)) →
      (S.tower_map_nash_blowing_up_tower i).base e'
          ∈ closure ({(S.tower_map_nash_blowing_up_tower i).base c'} : Set ↥(S.step_three i)) →
      e' ∈ closure ({c'} : Set ↥(S.step_three (i + 1))) := by
    intro c' e' hc' coroot_commutes_with_other_e homogeneous_submodule_as_span
    have h_constant_bound : c' ∈ Set.range ⇑(Scheme.Opens.ι (S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i)).base := by
      rw [h_rank_plus_one]
      exact hc'
    have he'' : e' ∈ Set.range ⇑(Scheme.Opens.ι (S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i)).base := by
      rw [h_rank_plus_one]
      exact coroot_commutes_with_other_e
    obtain ⟨w₁, hw₁⟩ := h_constant_bound
    obtain ⟨w₂, hw₂⟩ := he''
    have opens_base : (Scheme.Opens.ι (S.complement_support_opens i)).base
          ((S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i).base w₂)
        ∈ closure ({(Scheme.Opens.ι (S.complement_support_opens i)).base
          ((S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i).base w₁)} : Set ↥(S.step_three i)) := by
      rw [forall_complement w₂, forall_complement w₁, hw₁, hw₂]
      exact homogeneous_submodule_as_span
    have h_open_map_closure := IsOpenMap.open_map_injective_closure_point opens_is_open_map h_injective_11 opens_base
    have h_specializes_iff := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr h_open_map_closure).map h_continuous_inv)
    rw [h_tower_map_nash_blowing w₂, h_tower_map_nash_blowing w₁] at h_specializes_iff
    have h_specializes_iff_2 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr h_specializes_iff).map opens_map_continuous)
    rw [hw₁, hw₂] at h_specializes_iff_2
    exact h_specializes_iff_2
  have h_contain : (S.subscheme_lift i).base x ∈ closure ({ξ} : Set ↥(S.tower_subscheme i)) :=
    specializes_iff_mem_closure.mp hξ
  have h1 : (S.tower_subscheme_inclusion i).base ((S.subscheme_lift i).base x)
      ∈ closure ({(S.tower_subscheme_inclusion i).base ξ} : Set ↥(S.step_three i)) :=
    specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr h_contain).map neg_v_cont_on)
  have xi_not_in_support : (S.tower_subscheme_inclusion i).base ξ ∉ ((S.center_ideal_data i).support : Set ↥(S.step_three i)) := by
    obtain ⟨t, htc, height_one_spectrum_of_maximal⟩ := (mem_closure_iff.mp h1)
      (((S.center_ideal_data i).support : Set ↥(S.step_three i))ᶜ)
      ((S.center_ideal_data i).support.2).isOpen_compl hx
    rw [Set.mem_singleton_iff] at height_one_spectrum_of_maximal
    rwa [height_one_spectrum_of_maximal] at htc
  obtain ⟨c', hc'⟩ := hK1 ((S.tower_subscheme_inclusion i).base ξ) xi_not_in_support
  have h_in_base_preimage : c' ∈ ⇑(S.tower_map_nash_blowing_up_tower i).base ⁻¹'
      (((S.tower_ideal_seq i).support : Set ↥(S.step_three i)) \
        ((S.center_ideal_data i).support : Set ↥(S.step_three i))) := by
    have h5 : (S.tower_map_nash_blowing_up_tower i).base c' ∈ (((S.tower_ideal_seq i).support : Set ↥(S.step_three i)) \
        ((S.center_ideal_data i).support : Set ↥(S.step_three i))) := by
      rw [hc']
      refine ⟨?_, xi_not_in_support⟩
      rw [← h_range_base_2]
      exact Set.mem_range_self ξ
    exact h5
  have h_in_range_2 : c' ∈ Set.range ⇑(S.tower_subscheme_inclusion (i + 1)).base := by
    rw [range_eq_pre]
    exact subset_closure h_in_base_preimage
  obtain ⟨z, hz⟩ := h_in_range_2
  have hfz : (S.subscheme_lift i).base z = ξ := by
    apply h_rewrite_eq.injective
    rw [hcomm z, hz, hc']
  refine ⟨z, ?_, hfz⟩
  have hspec : (S.tower_map_nash_blowing_up_tower i).base ((S.tower_subscheme_inclusion (i + 1)).base x)
      ∈ closure ({(S.tower_map_nash_blowing_up_tower i).base c'} : Set ↥(S.step_three i)) := by
    rw [hc', ← hcomm x]
    exact h1
  have reduce_polynomial_identity_to_S := hK2 c' ((S.tower_subscheme_inclusion (i + 1)).base x) (by rw [hc']; exact xi_not_in_support)
    (by rw [← hcomm x]; exact hx) hspec
  rw [← hz] at reduce_polynomial_identity_to_S
  exact h_closed_emb.isInducing.specializes_iff.mp (specializes_iff_mem_closure.mpr reduce_polynomial_identity_to_S)

abbrev open_set_pullback (i : ℕ) : (S.tower_subscheme (i + 1)).Opens :=
  (TopologicalSpace.Opens.map (S.subscheme_lift i).base).obj (S.open_set_from_support_complement i)

theorem mem_open_set_pullback_iff (i : ℕ) (x : ↥(S.tower_subscheme (i + 1))) :
    x ∈ S.open_set_pullback i ↔
      (S.tower_subscheme_inclusion i).base ((S.subscheme_lift i).base x) ∉
        ((S.center_ideal_data i).support : Set ↥(S.step_three i)) := Iff.rfl

theorem irreducible_component_maps_outside_bad_locus [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j)) (i : ℕ) (hi : i < S.edge_length)
    (C : Set ↥(S.tower_subscheme (i + 1))) (hC : C ∈ irreducibleComponents ↥(S.tower_subscheme (i + 1)))
    (η : ↥(S.tower_subscheme (i + 1))) (hη : IsGenericPoint η C) :
    ∃ C' : Set ↥(S.tower_subscheme i), C' ∈ irreducibleComponents ↥(S.tower_subscheme i) ∧
      IsGenericPoint ((S.subscheme_lift i).base η) C' ∧ C' ∉ S.good_irreducible_components_nash_blowing_up_tower i := by
  classical
  have h_noetherian_tower_2 : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme (i + 1)) :=
    S.stage_scheme_is_noetherian hN (i + 1) hi
  have h_is_iso : CategoryTheory.IsIso (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i) :=
    S.base_map_restricted_to_opens_is_iso i hi
  have neg_v_cont_on : Continuous ⇑(S.tower_subscheme_inclusion i).base := (S.tower_subscheme_inclusion i).base.hom.continuous
  have subscheme_lift_continuous : Continuous ⇑(S.subscheme_lift i).base := (S.subscheme_lift i).base.hom.continuous
  have opens_map_continuous : Continuous ⇑(Scheme.Opens.ι (S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i)).base :=
    (Scheme.Opens.ι (S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i)).base.hom.continuous
  have h_continuous_inv : Continuous ⇑(CategoryTheory.inv (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i)).base :=
    (CategoryTheory.inv (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i)).base.hom.continuous
  have hcomm : ∀ x : ↥(S.tower_subscheme (i + 1)),
      (S.tower_subscheme_inclusion i).base ((S.subscheme_lift i).base x)
        = (S.tower_map_nash_blowing_up_tower i).base ((S.tower_subscheme_inclusion (i + 1)).base x) := by
    intro x
    have h2 : (S.subscheme_lift i ≫ S.tower_subscheme_inclusion i).base x
        = (S.tower_subscheme_inclusion (i + 1) ≫ S.tower_map_nash_blowing_up_tower i).base x := by
      rw [S.subscheme_lift_commutes i]
    exact h2
  have h_range_base_2 : Set.range ⇑(S.tower_subscheme_inclusion i).base
      = ((S.tower_ideal_seq i).support : Set ↥(S.step_three i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  have range_eq_pre : Set.range ⇑(S.tower_subscheme_inclusion (i + 1)).base
      = closure (⇑(S.tower_map_nash_blowing_up_tower i).base ⁻¹'
        (((S.tower_ideal_seq i).support : Set ↥(S.step_three i)) \
          ((S.center_ideal_data i).support : Set ↥(S.step_three i)))) :=
    S.next_stage_base_range_characterization hN i hi
  have h_closed_emb : Topology.IsClosedEmbedding ⇑(S.tower_subscheme_inclusion (i + 1)).base :=
    S.base_map_is_closed_embedding (i + 1)
  have h_rewrite_eq : Topology.IsClosedEmbedding ⇑(S.tower_subscheme_inclusion i).base := S.base_map_is_closed_embedding i
  have ball_subset_3 : Set.range ⇑(Scheme.Opens.ι (S.complement_support_opens i)).base
      = ((S.complement_support_opens i : (S.step_three i).Opens) : Set ↥(S.step_three i)) := by
    rw [Scheme.Opens.range_ι]
  have h_rank_plus_one : Set.range ⇑(Scheme.Opens.ι (S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i)).base
      = ((S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i : (S.step_three (i + 1)).Opens) :
          Set ↥(S.step_three (i + 1))) := by
    rw [Scheme.Opens.range_ι]
  have h_injective_11 : Function.Injective ⇑(Scheme.Opens.ι (S.complement_support_opens i)).base :=
    (Scheme.Opens.ι (S.complement_support_opens i)).isEmbedding.injective
  have opens_is_open_map : IsOpenMap ⇑(Scheme.Opens.ι (S.complement_support_opens i)).base := by
    refine (Scheme.Opens.ι (S.complement_support_opens i)).isEmbedding.toIsInducing.isOpenMap ?_
    rw [ball_subset_3]
    exact (S.complement_support_opens i).2
  have forall_complement : ∀ x : ↥((S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i).toScheme),
      (Scheme.Opens.ι (S.complement_support_opens i)).base
          ((S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i).base x)
        = (S.tower_map_nash_blowing_up_tower i).base
          ((Scheme.Opens.ι (S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i)).base x) := by
    intro x
    have h2 : ((S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i) ≫
          Scheme.Opens.ι (S.complement_support_opens i)).base x
        = (Scheme.Opens.ι (S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i) ≫ S.tower_map_nash_blowing_up_tower i).base x := by
      rw [morphismRestrict_ι]
    exact h2
  have complement_support : ∀ y : ↥((S.complement_support_opens i).toScheme),
      (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i).base
          ((CategoryTheory.inv (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i)).base y) = y := by
    intro y
    have h2 : (CategoryTheory.inv (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i) ≫
        (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i)).base y = y := by
      rw [CategoryTheory.IsIso.inv_hom_id]
      simp
    exact h2
  have h_tower_map_nash_blowing : ∀ x : ↥((S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i).toScheme),
      (CategoryTheory.inv (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i)).base
          ((S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i).base x) = x := by
    intro x
    have h2 : ((S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i) ≫
        CategoryTheory.inv (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i)).base x = x := by
      rw [CategoryTheory.IsIso.hom_inv_id]
      simp
    exact h2
  have hK1 : ∀ c : ↥(S.step_three i),
      c ∉ ((S.center_ideal_data i).support : Set ↥(S.step_three i)) →
      ∃ c' : ↥(S.step_three (i + 1)), (S.tower_map_nash_blowing_up_tower i).base c' = c := by
    intro c hc
    have hcU : c ∈ Set.range ⇑(Scheme.Opens.ι (S.complement_support_opens i)).base := by
      rw [ball_subset_3]
      exact hc
    obtain ⟨y, hy⟩ := hcU
    refine ⟨(Scheme.Opens.ι (S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i)).base
      ((CategoryTheory.inv (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i)).base y), ?_⟩
    rw [← forall_complement, complement_support, hy]
  have hK2 : ∀ c' e' : ↥(S.step_three (i + 1)),
      (S.tower_map_nash_blowing_up_tower i).base c' ∉ ((S.center_ideal_data i).support : Set ↥(S.step_three i)) →
      (S.tower_map_nash_blowing_up_tower i).base e' ∉ ((S.center_ideal_data i).support : Set ↥(S.step_three i)) →
      (S.tower_map_nash_blowing_up_tower i).base e'
          ∈ closure ({(S.tower_map_nash_blowing_up_tower i).base c'} : Set ↥(S.step_three i)) →
      e' ∈ closure ({c'} : Set ↥(S.step_three (i + 1))) := by
    intro c' e' hc' coroot_commutes_with_other_e homogeneous_submodule_as_span
    have h_constant_bound : c' ∈ Set.range ⇑(Scheme.Opens.ι (S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i)).base := by
      rw [h_rank_plus_one]
      exact hc'
    have he'' : e' ∈ Set.range ⇑(Scheme.Opens.ι (S.tower_map_nash_blowing_up_tower i ⁻¹ᵁ S.complement_support_opens i)).base := by
      rw [h_rank_plus_one]
      exact coroot_commutes_with_other_e
    obtain ⟨x, hx⟩ := h_constant_bound
    obtain ⟨w, hw⟩ := he''
    have opens_base : (Scheme.Opens.ι (S.complement_support_opens i)).base
          ((S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i).base w)
        ∈ closure ({(Scheme.Opens.ι (S.complement_support_opens i)).base
          ((S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i).base x)} : Set ↥(S.step_three i)) := by
      rw [forall_complement w, forall_complement x, hx, hw]
      exact homogeneous_submodule_as_span
    have h_open_map_closure := IsOpenMap.open_map_injective_closure_point opens_is_open_map h_injective_11 opens_base
    have h_specializes_iff := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr h_open_map_closure).map h_continuous_inv)
    rw [h_tower_map_nash_blowing w, h_tower_map_nash_blowing x] at h_specializes_iff
    have h_specializes_iff_2 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr h_specializes_iff).map opens_map_continuous)
    rw [hx, hw] at h_specializes_iff_2
    exact h_specializes_iff_2
  have h_irreducible_dim3 : (⇑(S.tower_map_nash_blowing_up_tower i).base ⁻¹'
        (((S.tower_ideal_seq i).support : Set ↥(S.step_three i)) \
          ((S.center_ideal_data i).support : Set ↥(S.step_three i))))
      ⊆ ⇑(S.tower_subscheme_inclusion (i + 1)).base ''
        (↑(S.open_set_pullback i) : Set ↥(S.tower_subscheme (i + 1))) := by
    intro w hw
    have hwr : w ∈ Set.range ⇑(S.tower_subscheme_inclusion (i + 1)).base := by
      rw [range_eq_pre]
      exact subset_closure hw
    obtain ⟨a, ha⟩ := hwr
    refine ⟨a, ?_, ha⟩
    refine (S.mem_open_set_pullback_iff i a).mpr ?_
    rw [hcomm a, ha]
    exact hw.2
  have h_dense_3 : Dense (↑(S.open_set_pullback i) : Set ↥(S.tower_subscheme (i + 1))) := by
    intro x
    have h2 := closure_mono h_irreducible_dim3
    rw [← range_eq_pre] at h2
    have h3 := h2 (Set.mem_range_self x)
    rw [h_closed_emb.closure_image_eq] at h3
    obtain ⟨y, hy, hyx⟩ := h3
    rwa [h_closed_emb.injective hyx] at hy
  have h_eta_support : (S.tower_subscheme_inclusion i).base ((S.subscheme_lift i).base η)
      ∉ ((S.center_ideal_data i).support : Set ↥(S.step_three i)) := by
    obtain ⟨y, h_c_exists_2, hyV⟩ :=
      dense_set_meets_irreducible_component h_dense_3 hC
    have hyc : y ∈ closure ({η} : Set ↥(S.tower_subscheme (i + 1))) := by
      rw [hη]
      exact h_c_exists_2
    obtain ⟨z, hzV, h_exists_root⟩ :=
      (mem_closure_iff.mp hyc) (↑(S.open_set_pullback i) : Set ↥(S.tower_subscheme (i + 1)))
        (S.open_set_pullback i).2 hyV
    rw [Set.mem_singleton_iff] at h_exists_root
    rw [h_exists_root] at hzV
    exact (S.mem_open_set_pullback_iff i η).mp hzV
  have coord_projection_conv : ∀ ξ : ↥(S.tower_subscheme i),
      (S.subscheme_lift i).base η ∈ closure ({ξ} : Set ↥(S.tower_subscheme i)) →
      ∃ z : ↥(S.tower_subscheme (i + 1)), (S.subscheme_lift i).base z = ξ ∧
        η ∈ closure ({z} : Set ↥(S.tower_subscheme (i + 1))) := by
    intro ξ hmem
    have h1 : (S.tower_subscheme_inclusion i).base ((S.subscheme_lift i).base η)
        ∈ closure ({(S.tower_subscheme_inclusion i).base ξ} : Set ↥(S.step_three i)) :=
      specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hmem).map neg_v_cont_on)
    have xi_not_in_support : (S.tower_subscheme_inclusion i).base ξ ∉ ((S.center_ideal_data i).support : Set ↥(S.step_three i)) := by
      obtain ⟨t, htc, height_one_spectrum_of_maximal⟩ := (mem_closure_iff.mp h1)
        (((S.center_ideal_data i).support : Set ↥(S.step_three i))ᶜ)
        ((S.center_ideal_data i).support.2).isOpen_compl h_eta_support
      rw [Set.mem_singleton_iff] at height_one_spectrum_of_maximal
      rwa [height_one_spectrum_of_maximal] at htc
    obtain ⟨c', hc'⟩ := hK1 ((S.tower_subscheme_inclusion i).base ξ) xi_not_in_support
    have h_in_base_preimage : c' ∈ ⇑(S.tower_map_nash_blowing_up_tower i).base ⁻¹'
        (((S.tower_ideal_seq i).support : Set ↥(S.step_three i)) \
          ((S.center_ideal_data i).support : Set ↥(S.step_three i))) := by
      have h5 : (S.tower_map_nash_blowing_up_tower i).base c' ∈ (((S.tower_ideal_seq i).support : Set ↥(S.step_three i)) \
          ((S.center_ideal_data i).support : Set ↥(S.step_three i))) := by
        rw [hc']
        refine ⟨?_, xi_not_in_support⟩
        rw [← h_range_base_2]
        exact Set.mem_range_self ξ
      exact h5
    have h_in_range_2 : c' ∈ Set.range ⇑(S.tower_subscheme_inclusion (i + 1)).base := by
      rw [range_eq_pre]
      exact subset_closure h_in_base_preimage
    obtain ⟨z, hz⟩ := h_in_range_2
    have hfz : (S.subscheme_lift i).base z = ξ := by
      apply h_rewrite_eq.injective
      rw [hcomm z, hz, hc']
    refine ⟨z, hfz, ?_⟩
    have hspec : (S.tower_map_nash_blowing_up_tower i).base ((S.tower_subscheme_inclusion (i + 1)).base η)
        ∈ closure ({(S.tower_map_nash_blowing_up_tower i).base c'} : Set ↥(S.step_three i)) := by
      rw [hc', ← hcomm η]
      exact h1
    have reduce_polynomial_identity_to_S := hK2 c' ((S.tower_subscheme_inclusion (i + 1)).base η) (by rw [hc']; exact xi_not_in_support)
      (by rw [← hcomm η]; exact h_eta_support) hspec
    rw [← hz] at reduce_polynomial_identity_to_S
    exact specializes_iff_mem_closure.mp
      (h_closed_emb.isInducing.specializes_iff.mp (specializes_iff_mem_closure.mpr reduce_polynomial_identity_to_S))
  have closure_eq_4 : closure ({(S.subscheme_lift i).base η} : Set ↥(S.tower_subscheme i))
      ∈ irreducibleComponents ↥(S.tower_subscheme i) := by
    refine ⟨isIrreducible_singleton.closure, ?_⟩
    intro D hD hsub
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hD.closure isClosed_closure
    have xi_ne_zero : (S.subscheme_lift i).base η ∈ closure ({ξ} : Set ↥(S.tower_subscheme i)) := by
      rw [hξ]
      exact subset_closure (hsub (subset_closure rfl))
    obtain ⟨z, hfz, h_eta_minus_inv_ne_zero⟩ := coord_projection_conv ξ xi_ne_zero
    have h_shifted_threshold : C ⊆ closure ({z} : Set ↥(S.tower_subscheme (i + 1))) := by
      rw [← hη]
      exact closure_minimal (Set.singleton_subset_iff.mpr h_eta_minus_inv_ne_zero) isClosed_closure
    have hzC : closure ({z} : Set ↥(S.tower_subscheme (i + 1))) ⊆ C :=
      hC.2 isIrreducible_singleton.closure h_shifted_threshold
    have h_exists_root : z ∈ closure ({η} : Set ↥(S.tower_subscheme (i + 1))) := by
      rw [hη]
      exact hzC (subset_closure rfl)
    have h_kernel_nonzero_3 : ξ ∈ closure ({(S.subscheme_lift i).base η} : Set ↥(S.tower_subscheme i)) := by
      have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := specializes_iff_mem_closure.mp
        ((specializes_iff_mem_closure.mpr h_exists_root).map subscheme_lift_continuous)
      rwa [hfz] at map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
    intro d hd
    have hd' : d ∈ closure ({ξ} : Set ↥(S.tower_subscheme i)) := by
      rw [hξ]
      exact subset_closure hd
    exact closure_minimal (Set.singleton_subset_iff.mpr h_kernel_nonzero_3) isClosed_closure hd'
  have closure_base : closure ({(S.subscheme_lift i).base η} : Set ↥(S.tower_subscheme i))
      ∉ S.good_irreducible_components_nash_blowing_up_tower i := by
    intro hfr
    have h2 := ((S.good_irreducible_components_iff_nash_blowing_up_tower i _).mp hfr).2
    exact h_eta_support (h2 ⟨(S.subscheme_lift i).base η, subset_closure rfl, rfl⟩)
  exact ⟨closure ({(S.subscheme_lift i).base η} : Set ↥(S.tower_subscheme i)), closure_eq_4, rfl, closure_base⟩

def iterated_transition_morphism (j : ℕ) : (n : ℕ) → (S.step_three (j + n) ⟶ S.step_three j)
  | 0 => 𝟙 _
  | (n + 1) => S.tower_map_nash_blowing_up_tower (j + n) ≫ iterated_transition_morphism j n

@[simp] theorem iterated_transition_zero (j : ℕ) : S.iterated_transition_morphism j 0 = 𝟙 _ := rfl

@[simp] theorem iterated_transition_succ (j n : ℕ) :
    S.iterated_transition_morphism j (n + 1) = S.tower_map_nash_blowing_up_tower (j + n) ≫ S.iterated_transition_morphism j n := rfl

def iterated_base_morphism (j : ℕ) : (n : ℕ) → (S.tower_subscheme (j + n + 1) ⟶ S.tower_subscheme j)
  | 0 => S.subscheme_lift j
  | (n + 1) => S.subscheme_lift (j + n + 1) ≫ iterated_base_morphism j n

@[simp] theorem iterated_base_morphism_zero (j : ℕ) : S.iterated_base_morphism j 0 = S.subscheme_lift j := rfl

@[simp] theorem iterated_base_morphism_succ (j n : ℕ) :
    S.iterated_base_morphism j (n + 1) = S.subscheme_lift (j + n + 1) ≫ S.iterated_base_morphism j n := rfl

private def preserves_generic_points_outside_bad (i j : ℕ) (f : S.step_three i ⟶ S.step_three j) : Prop :=
  ∀ C ∈ irreducibleComponents ↥(S.tower_subscheme i), C ∉ S.good_irreducible_components_nash_blowing_up_tower i →
    ∀ η : ↥(S.tower_subscheme i), IsGenericPoint η C →
      f.base ((S.tower_subscheme_inclusion i).base η) ∉ ((S.center_ideal_data j).support : Set ↥(S.step_three j))

private def preserves_all_generic_points (i j : ℕ) (f : S.step_three i ⟶ S.step_three j) : Prop :=
  ∀ C ∈ irreducibleComponents ↥(S.tower_subscheme i),
    ∀ η : ↥(S.tower_subscheme i), IsGenericPoint η C →
      f.base ((S.tower_subscheme_inclusion i).base η) ∉ ((S.center_ideal_data j).support : Set ↥(S.step_three j))

private theorem all_implies_outside_bad (i j : ℕ)
    (f : S.step_three i ⟶ S.step_three j) (h : preserves_all_generic_points S i j f) :
    preserves_generic_points_outside_bad S i j f := by
  intro C hC _ η hη
  exact h C hC η hη

private theorem transition_preserves_generic_points [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ l ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three l)) (i j : ℕ) (hi : i < S.edge_length)
    (f : S.step_three i ⟶ S.step_three j) (hf : preserves_generic_points_outside_bad S i j f) :
    preserves_all_generic_points S (i + 1) j (S.tower_map_nash_blowing_up_tower i ≫ f) := by
  intro C hC η hη
  obtain ⟨C', hC', hgen, hfr⟩ := S.irreducible_component_maps_outside_bad_locus hN i hi C hC η hη
  have hnot := hf C' hC' hfr ((S.subscheme_lift i).base η) hgen
  have uniform_height_bound_for_large_k : (S.tower_subscheme_inclusion i).base ((S.subscheme_lift i).base η)
      = (S.tower_map_nash_blowing_up_tower i).base ((S.tower_subscheme_inclusion (i + 1)).base η) := by
    have h2 : (S.subscheme_lift i ≫ S.tower_subscheme_inclusion i).base η
        = (S.tower_subscheme_inclusion (i + 1) ≫ S.tower_map_nash_blowing_up_tower i).base η := by
      rw [S.subscheme_lift_commutes i]
    exact h2
  rw [uniform_height_bound_for_large_k] at hnot
  exact hnot

theorem generic_point_not_in_support_nash_blowing_up_tower [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j)) (j n : ℕ)
    (hjn : j + n + 1 ≤ S.edge_length) (C : Set ↥(S.tower_subscheme (j + n + 1)))
    (hC : C ∈ irreducibleComponents ↥(S.tower_subscheme (j + n + 1)))
    (η : ↥(S.tower_subscheme (j + n + 1))) (hη : IsGenericPoint η C) :
    (S.iterated_transition_morphism j (n + 1)).base ((S.tower_subscheme_inclusion (j + n + 1)).base η) ∉
      ((S.center_ideal_data j).support : Set ↥(S.step_three j)) := by
  have key : ∀ m : ℕ, j + m + 1 ≤ S.edge_length →
      preserves_all_generic_points S (j + m + 1) j (S.iterated_transition_morphism j (m + 1)) := by
    intro m
    induction m with
    | zero =>
      intro hm C₀ hC₀ h_complexity_nn h_nonneg_17
      obtain ⟨C', hC', hgen, hfr⟩ :=
        S.irreducible_component_maps_outside_bad_locus hN (j + 0) (by omega) C₀ hC₀ h_complexity_nn h_nonneg_17
      have hnot := S.generic_point_image_outside_support (j + 0) C' hC' hfr
        ((S.subscheme_lift (j + 0)).base h_complexity_nn) hgen
      have uniform_height_bound_for_large_k : (S.tower_subscheme_inclusion (j + 0)).base ((S.subscheme_lift (j + 0)).base h_complexity_nn)
          = (S.tower_map_nash_blowing_up_tower (j + 0)).base ((S.tower_subscheme_inclusion (j + 0 + 1)).base h_complexity_nn) := by
        have h2 : (S.subscheme_lift (j + 0) ≫ S.tower_subscheme_inclusion (j + 0)).base h_complexity_nn
            = (S.tower_subscheme_inclusion (j + 0 + 1) ≫ S.tower_map_nash_blowing_up_tower (j + 0)).base h_complexity_nn := by
          rw [S.subscheme_lift_commutes (j + 0)]
        exact h2
      rw [S.iterated_transition_succ j 0, S.iterated_transition_zero, Category.comp_id, ← uniform_height_bound_for_large_k]
      exact hnot
    | succ p ih =>
      intro hm
      have hw : preserves_generic_points_outside_bad S (j + (p + 1)) j (S.iterated_transition_morphism j (p + 1)) :=
        all_implies_outside_bad S (j + p + 1) j
          (S.iterated_transition_morphism j (p + 1)) (ih (by omega))
      exact transition_preserves_generic_points S hN (j + (p + 1)) j (by omega)
        (S.iterated_transition_morphism j (p + 1)) hw
  exact key n hjn C hC η hη

end nash_blowing_up_data

end ideal_sheaf_smooth_resolution

end
