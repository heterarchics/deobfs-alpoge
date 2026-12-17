import Mathlib
import Background.blowup_factorization
import Background.noetherian_preservation
import Background.going_down_krull_dim
import Background.irreducible_component_topology
import Background.irreducible_topology_properties
import Background.closed_immersion_pullback
import Background.ideal_sheaf_cover_invariants
import Background.pullback_torsion_data
import Background.monomial_ideal_ordering
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem irreducible_component_char {α : Type*}
    [TopologicalSpace α] (s : Set α) :
    s ∈ irreducibleComponents α ↔
      IsIrreducible s ∧ ∀ t : Set α, IsIrreducible t → s ⊆ t → t ⊆ s :=
  ⟨fun h => ⟨h.1, fun _ ht hst => h.2 ht hst⟩, fun h => ⟨h.1, fun t ht hst => h.2 t ht hst⟩⟩

private theorem irreducible_components_closed_embedding {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hf : Topology.IsClosedEmbedding f) {S : Set β}
    (hr : Set.range f = S) (C : Set β) :
    (IsIrreducible C ∧ C ⊆ S ∧ ∀ C' : Set β, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C)
      ↔ ∃ D ∈ irreducibleComponents α, f '' D = C := by
  constructor
  · rintro ⟨hirr, hsub, hmax⟩
    have cramer_rule_det : C ⊆ Set.range f := by rw [hr]; exact hsub
    have h_zero_locus_prop : f '' (f ⁻¹' C) = C := Set.image_preimage_eq_of_subset cramer_rule_det
    refine ⟨f ⁻¹' C, (irreducible_component_char _).mpr ⟨?_, ?_⟩, h_zero_locus_prop⟩
    · exact isEmbedding_preimage_irreducible hf.toIsEmbedding hirr cramer_rule_det
    · intro t ht h_diff_det x hx
      have image_irreducible : IsIrreducible (f '' t) := ht.image f hf.continuous.continuousOn
      have h_c_le_t : C ⊆ f '' t := by
        rw [← h_zero_locus_prop]
        exact Set.image_mono h_diff_det
      have htS : f '' t ⊆ S := by
        rw [← hr]
        exact Set.image_subset_range _ _
      have heq : f '' t = C := hmax _ image_irreducible h_c_le_t htS
      have hmem : f x ∈ C := by
        rw [← heq]
        exact ⟨x, hx, rfl⟩
      exact hmem
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨h_irred_component, irreducible_component_char_2⟩ := (irreducible_component_char _).mp hD
    refine ⟨h_irred_component.image f hf.continuous.continuousOn, ?_, ?_⟩
    · rw [← hr]
      exact Set.image_subset_range _ _
    · intro C' hC' h_support_subset_2 hS'
      have c_prime_subset_range : C' ⊆ Set.range f := by rw [hr]; exact hS'
      have kernel_nonzero_result : IsIrreducible (f ⁻¹' C') :=
        isEmbedding_preimage_irreducible hf.toIsEmbedding hC' c_prime_subset_range
      have h_d_mul_d_inv : D ⊆ f ⁻¹' C' := fun x hx => h_support_subset_2 ⟨x, hx, rfl⟩
      have h1 : f ⁻¹' C' ⊆ D := irreducible_component_char_2 _ kernel_nonzero_result h_d_mul_d_inv
      have h2 : f '' (f ⁻¹' C') = C' := Set.image_preimage_eq_of_subset c_prime_subset_range
      apply Set.Subset.antisymm
      · rw [← h2]
        exact Set.image_mono h1
      · exact h_support_subset_2

theorem boundary_components_membership {Y : Scheme.{u}}
    (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) (C : Set ↥Y) :
    C ∈ maximal_irreducible_components L J ↔
      ∃ D ∈ irreducibleComponents ↥(sup_ideal_from_list L J).subscheme,
        ⇑(sup_ideal_from_list L J).subschemeι '' D = C := by
  have h_next_component : Topology.IsClosedEmbedding ⇑(sup_ideal_from_list L J).subschemeι :=
    Scheme.Hom.isClosedEmbedding (sup_ideal_from_list L J).subschemeι
  have hrange : Set.range ⇑(sup_ideal_from_list L J).subschemeι
      = (↑(sup_ideal_from_list L J).support : Set ↥Y) :=
    Scheme.IdealSheafData.range_subschemeι _
  exact irreducible_components_closed_embedding h_next_component hrange C

theorem boundary_components_is_closed {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (C : Set ↥Y) (hC : C ∈ maximal_irreducible_components L J) : IsClosed C := by
  obtain ⟨D, hD, rfl⟩ := (boundary_components_membership L J C).mp hC
  exact (Scheme.Hom.isClosedEmbedding (sup_ideal_from_list L J).subschemeι).isClosedMap _
    (isClosed_of_mem_irreducibleComponents _ hD)

theorem boundary_components_finite (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (J : Finset (Fin T.boundary.length)) : (maximal_irreducible_components T.boundary J).Finite := by
  have := hT.noetherian_scheme_from_condition
  have : TopologicalSpace.NoetherianSpace ↥(sup_ideal_from_list T.boundary J).subscheme := inferInstance
  have h : maximal_irreducible_components T.boundary J =
      (fun D => ⇑(sup_ideal_from_list T.boundary J).subschemeι '' D) ''
        irreducibleComponents ↥(sup_ideal_from_list T.boundary J).subscheme := by
    ext C
    rw [boundary_components_membership]
    exact Iff.rfl
  rw [h]
  exact Set.Finite.image _ (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ..)

private theorem boundary_components_pairwise_disjoint_smooth (T : torsion_data.{u})
    (J : Finset (Fin T.boundary.length))
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth ((sup_ideal_from_list T.boundary J).subschemeι ≫ T.stratum_inclusion)) :
    ∀ C₁ ∈ irreducibleComponents ↥(sup_ideal_from_list T.boundary J).subscheme,
      ∀ C₂ ∈ irreducibleComponents ↥(sup_ideal_from_list T.boundary J).subscheme,
        (C₁ ∩ C₂).Nonempty → C₁ = C₂ := by
  have := aeval_homogeneous_scaling_span_integrality_transcendence
  rintro C₁ h₁ C₂ h₂ ⟨x, hx₁, hx₂⟩
  exact irreducible_components_meet_is_equal _
    (fun z => smooth_map_stalk_domain ((sup_ideal_from_list T.boundary J).subschemeι ≫ T.stratum_inclusion) z)
    h₁ h₂ hx₁ hx₂

theorem boundary_components_distinct_disjoint (T : torsion_data.{u})
    (J : Finset (Fin T.boundary.length))
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth ((sup_ideal_from_list T.boundary J).subschemeι ≫ T.stratum_inclusion))
    (C C' : Set ↥T.scheme) (hC : C ∈ maximal_irreducible_components T.boundary J)
    (hC' : C' ∈ maximal_irreducible_components T.boundary J) (kernel_nonzero : C ≠ C') : Disjoint C C' := by
  obtain ⟨D, hD, rfl⟩ := (boundary_components_membership _ _ _).mp hC
  obtain ⟨D', hD', rfl⟩ := (boundary_components_membership _ _ _).mp hC'
  have hinj : Function.Injective ⇑(sup_ideal_from_list T.boundary J).subschemeι :=
    (Scheme.Hom.isClosedEmbedding (sup_ideal_from_list T.boundary J).subschemeι).injective
  rw [Set.disjoint_left]
  rintro x ⟨d, hd, rfl⟩ ⟨d', hd', he⟩
  have iterated_deriv_eq : d' = d := hinj he
  subst iterated_deriv_eq
  have h_d_mul_d_inv : D = D' :=
    boundary_components_pairwise_disjoint_smooth T J aeval_homogeneous_scaling_span_integrality_transcendence D hD D' hD' ⟨d', hd, hd'⟩
  exact kernel_nonzero (by rw [h_d_mul_d_inv])

theorem boundary_components_union_preimage_open (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (J : Finset (Fin T.boundary.length))
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth ((sup_ideal_from_list T.boundary J).subschemeι ≫ T.stratum_inclusion))
    (𝒞 : Set (Set ↥T.scheme)) (h𝒞 : 𝒞 ⊆ maximal_irreducible_components T.boundary J) :
    IsOpen (⇑(sup_ideal_from_list T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞) := by
  have := hT.noetherian_scheme_from_condition
  have : TopologicalSpace.NoetherianSpace ↥(sup_ideal_from_list T.boundary J).subscheme := inferInstance
  have hinj : Function.Injective ⇑(sup_ideal_from_list T.boundary J).subschemeι :=
    (Scheme.Hom.isClosedEmbedding (sup_ideal_from_list T.boundary J).subschemeι).injective
  have key : ⇑(sup_ideal_from_list T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞 =
      ⋃₀ {D : Set ↥(sup_ideal_from_list T.boundary J).subscheme |
        D ∈ irreducibleComponents ↥(sup_ideal_from_list T.boundary J).subscheme ∧
          ⇑(sup_ideal_from_list T.boundary J).subschemeι '' D ∈ 𝒞} := by
    apply Set.Subset.antisymm
    · rintro x hx
      obtain ⟨C, c_witness, hxC⟩ := hx
      obtain ⟨D, hD, rfl⟩ := (boundary_components_membership _ _ _).mp (h𝒞 c_witness)
      obtain ⟨d, hd, hde⟩ := hxC
      have hdx : d = x := hinj hde
      subst hdx
      exact ⟨D, ⟨hD, c_witness⟩, hd⟩
    · rintro x ⟨D, ⟨hD, h_mem_set_3⟩, hxD⟩
      exact ⟨⇑(sup_ideal_from_list T.boundary J).subschemeι '' D, h_mem_set_3, ⟨x, hxD, rfl⟩⟩
  rw [key]
  exact union_of_irreducible_components_open
    (boundary_components_pairwise_disjoint_smooth T J aeval_homogeneous_scaling_span_integrality_transcendence) (fun D hD => hD.1)

theorem boundary_section_support_eq_union (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ maximal_irreducible_components T.boundary J)
    (base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    (↑(ideal_sheaf_data_from_cover T.boundary J 𝒞 base_result_concludes_main_package).support : Set ↥T.scheme) = ⋃₀ 𝒞 := by
  have := hT.noetherian_scheme_from_condition
  have : TopologicalSpace.NoetherianSpace ↥(sup_ideal_from_list T.boundary J).subscheme := inferInstance
  have hqc : QuasiCompact ((subscheme_open_from_cover T.boundary J 𝒞 base_result_concludes_main_package).ι ≫
      (sup_ideal_from_list T.boundary J).subschemeι) := inferInstance
  have hsub : ⋃₀ 𝒞 ⊆ Set.range ⇑(sup_ideal_from_list T.boundary J).subschemeι := by
    rintro x ⟨C, hC, hxC⟩
    obtain ⟨D, hD, rfl⟩ := (boundary_components_membership _ _ _).mp (h𝒞 hC)
    obtain ⟨d, hd, rfl⟩ := hxC
    exact ⟨d, rfl⟩
  have h0 : ⇑((subscheme_open_from_cover T.boundary J 𝒞 base_result_concludes_main_package).ι ≫ (sup_ideal_from_list T.boundary J).subschemeι)
      = ⇑(sup_ideal_from_list T.boundary J).subschemeι ∘ ⇑(subscheme_open_from_cover T.boundary J 𝒞 base_result_concludes_main_package).ι := rfl
  have norm_inv_two_real_le_one : Set.range ⇑(subscheme_open_from_cover T.boundary J 𝒞 base_result_concludes_main_package).ι
      = ⇑(sup_ideal_from_list T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞 :=
    Scheme.Opens.range_ι _
  have hrange : Set.range ⇑((subscheme_open_from_cover T.boundary J 𝒞 base_result_concludes_main_package).ι ≫
      (sup_ideal_from_list T.boundary J).subschemeι) = ⋃₀ 𝒞 := by
    rw [h0, Set.range_comp, norm_inv_two_real_le_one]
    exact Set.image_preimage_eq_of_subset hsub
  have hfin : 𝒞.Finite := (boundary_components_finite T hT J).subset h𝒞
  have hclosed : IsClosed (⋃₀ 𝒞) := by
    rw [Set.sUnion_eq_biUnion]
    exact hfin.isClosed_biUnion
      (fun C hC => boundary_components_is_closed T.boundary J C (h𝒞 hC))
  have h1 : (↑(ideal_sheaf_data_from_cover T.boundary J 𝒞 base_result_concludes_main_package).support : Set ↥T.scheme)
      = closure (Set.range ⇑((subscheme_open_from_cover T.boundary J 𝒞 base_result_concludes_main_package).ι ≫
          (sup_ideal_from_list T.boundary J).subschemeι)) :=
    Scheme.Hom.support_ker _
  rw [h1, hrange]
  exact hclosed.closure_eq

end ideal_sheaf_smooth_resolution

end
