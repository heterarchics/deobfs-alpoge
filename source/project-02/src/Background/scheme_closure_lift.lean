import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.blowup_complement_iso
import Background.blowup_factorization
import Background.noetherian_preservation
import Background.difference_ideal_sheaf
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.closed_immersion_pullback
import Background.pullback_torsion_data
import Background.monomial_ideal_ordering
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem noetherian_maximal_irreducible_open_separation {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.NoetherianSpace α] (A : Set α) (hA : IsClosed A) (C : Set α)
    (hC : IsIrreducible C) (hCA : C ⊆ A)
    (hmax : ∀ C' : Set α, IsIrreducible C' → C ⊆ C' → C' ⊆ A → C' = C) :
    ∃ O : Set α, IsOpen O ∧ (O ∩ A).Nonempty ∧ O ∩ A ⊆ C := by
  classical
  obtain ⟨S, hirr, hsup⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finset_irreducible
      (⟨A, hA⟩ : TopologicalSpace.Closeds α)
  have hcoe : ∀ S' : Finset (TopologicalSpace.Closeds α),
      ((S'.sup id : TopologicalSpace.Closeds α) : Set α) = ⋃ k ∈ S', (k : Set α) := by
    intro S'
    refine Finset.induction_on S' ?_ ?_
    · simp
    · intro a S'' _ ih
      simp [Finset.sup_insert, ih]
  have hA' : A = ⋃ k ∈ S, (k : Set α) :=
    (congrArg (fun s : TopologicalSpace.Closeds α => (s : Set α)) hsup).trans (hcoe S)
  obtain ⟨T, ht_def⟩ : ∃ T : Finset (TopologicalSpace.Closeds α),
      T = S.filter (fun k : TopologicalSpace.Closeds α => ¬ ((k : Set α) ⊆ C)) := ⟨_, rfl⟩
  have h_algebra_map_in_e : ∀ k : TopologicalSpace.Closeds α,
      k ∈ T ↔ k ∈ S ∧ ¬ ((k : Set α) ⊆ C) := by
    intro k
    rw [ht_def]
    exact Finset.mem_filter
  have h_irred_component_closed : IsClosed (⋃ k ∈ T, (k : Set α)) :=
    Set.Finite.isClosed_biUnion (Finset.finite_toSet _) (fun k _ => k.2)
  refine ⟨(⋃ k ∈ T, (k : Set α))ᶜ, h_irred_component_closed.isOpen_compl, ?_, ?_⟩
  · by_contra hemp
    have a_in_ball : A ⊆ ⋃ k ∈ T, (k : Set α) := by
      intro z hz
      by_contra hz'
      exact hemp ⟨z, hz', hz⟩
    obtain ⟨s, h_mul_le_19, hCs⟩ :=
      isIrreducible_iff_sUnion_isClosed.mp hC
        (T.image fun k : TopologicalSpace.Closeds α => (k : Set α))
        (by
          intro z hz
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
          exact k.2)
        (by
          refine hCA.trans (a_in_ball.trans ?_)
          intro z hz
          obtain ⟨k, hk, null_space_span_bound_bounded_integral_element⟩ := Set.mem_iUnion₂.mp hz
          exact Set.mem_sUnion.mpr
            ⟨(k : Set α), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk), null_space_span_bound_bounded_integral_element⟩)
    obtain ⟨k, h_length_bound_5, rfl⟩ := Finset.mem_image.mp h_mul_le_19
    have h_local_property : k ∈ S := ((h_algebra_map_in_e k).mp h_length_bound_5).1
    have h_mul_le_mul_20 : (k : Set α) ⊆ A := by
      rw [hA']
      exact fun z hz => Set.mem_iUnion₂.mpr ⟨k, h_local_property, hz⟩
    exact ((h_algebra_map_in_e k).mp h_length_bound_5).2 (le_of_eq (hmax (k : Set α) (hirr ⟨k, h_local_property⟩) hCs h_mul_le_mul_20))
  · rintro z ⟨h_xj_in_o, h_z_in_analytic⟩
    rw [hA'] at h_z_in_analytic
    obtain ⟨k, h_local_property, null_space_span_bound_bounded_integral_element⟩ := Set.mem_iUnion₂.mp h_z_in_analytic
    by_cases hk : (k : Set α) ⊆ C
    · exact hk null_space_span_bound_bounded_integral_element
    · exact absurd (Set.mem_iUnion₂.mpr ⟨k, (h_algebra_map_in_e k).mpr ⟨h_local_property, hk⟩, null_space_span_bound_bounded_integral_element⟩) h_xj_in_o

theorem closure_point_lift_via_homeomorphism {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (p : α → Prop) (q : β → Prop) (f : α → β) (e : {x : α // p x} ≃ₜ {y : β // q y})
    (he : ∀ x : {x : α // p x}, ((e x : β)) = f (x : α))
    (ξ : β) (hξ : q ξ) (y : α) (hy : p y) (hs : f y ∈ closure ({ξ} : Set β)) :
    ∃ x : α, p x ∧ f x = ξ ∧ y ∈ closure ({x} : Set α) := by
  refine ⟨((e.symm ⟨ξ, hξ⟩ : {x : α // p x}) : α), (e.symm ⟨ξ, hξ⟩).2, ?_, ?_⟩
  · have h1 := he (e.symm ⟨ξ, hξ⟩)
    rw [← h1]
    simp
  · have h2 : ((e ⟨y, hy⟩ : {z : β // q z}) : β) ∈ closure ({ξ} : Set β) := by
      rw [he ⟨y, hy⟩]
      exact hs
    have h3 : (e ⟨y, hy⟩) ∈ closure ({(⟨ξ, hξ⟩ : {z : β // q z})} : Set {z : β // q z}) := by
      rw [closure_subtype, Set.image_singleton]
      exact h2
    have h4 := Set.mem_image_of_mem (⇑e.symm) h3
    rw [e.symm.image_closure, Set.image_singleton, Homeomorph.symm_apply_apply] at h4
    have h5 := closure_subtype.mp h4
    rwa [Set.image_singleton] at h5

theorem scheme_closure_point_lift {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (h : normalized_blowup π Z) (ξ : ↥X) (hξ : ξ ∉ Z.support)
    (y : ↥X') (hy : π y ∉ Z.support) (hs : π y ∈ closure ({ξ} : Set ↥X)) :
    ∃ x : ↥X', π x = ξ ∧ y ∈ closure ({x} : Set ↥X') := by
  have h1 := h.restrict_embedding_to_smaller_subalgebra Z.support.compl
  rw [comap_support_compl_is_top Z] at h1
  have hiso : IsIso (π ∣_ Z.support.compl) := h1.is_iso_of_top_admissible
  obtain ⟨e, he⟩ : ∃ e : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)} ≃ₜ
      {b : ↥X // b ∈ Z.support.compl},
      ∀ a : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)},
        ((e a : ↥X)) = (⇑π.base) (a : ↥X') :=
    ⟨Scheme.homeoOfIso (asIso (π ∣_ Z.support.compl)),
      fun a => morphismRestrict_base_coe π Z.support.compl a⟩
  have neg_varpi_le_xi : ξ ∈ Z.support.compl := hξ
  have hy' : y ∈ (π ⁻¹ᵁ Z.support.compl) := hy
  obtain ⟨x, -, hx1, hx2⟩ :=
    closure_point_lift_via_homeomorphism (fun a : ↥X' => a ∈ (π ⁻¹ᵁ Z.support.compl))
      (fun b : ↥X => b ∈ Z.support.compl) (fun a => (⇑π.base) a) e he ξ neg_varpi_le_xi y hy' hs
  exact ⟨x, hx1, hx2⟩

theorem scheme_morphism_injective_away_from_support {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (h : normalized_blowup π Z) (x y : ↥X')
    (hx : π x ∉ Z.support) (hy : π y ∉ Z.support) (hxy : π x = π y) : x = y := by
  have h1 := h.restrict_embedding_to_smaller_subalgebra Z.support.compl
  rw [comap_support_compl_is_top Z] at h1
  have hiso : IsIso (π ∣_ Z.support.compl) := h1.is_iso_of_top_admissible
  obtain ⟨e, he⟩ : ∃ e : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)} ≃ₜ
      {b : ↥X // b ∈ Z.support.compl},
      ∀ a : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)},
        ((e a : ↥X)) = (⇑π.base) (a : ↥X') :=
    ⟨Scheme.homeoOfIso (asIso (π ∣_ Z.support.compl)),
      fun a => morphismRestrict_base_coe π Z.support.compl a⟩
  have hx' : x ∈ (π ⁻¹ᵁ Z.support.compl) := hx
  have hy' : y ∈ (π ⁻¹ᵁ Z.support.compl) := hy
  have key : e ⟨x, hx'⟩ = e ⟨y, hy'⟩ := by
    apply Subtype.ext
    rw [he ⟨x, hx'⟩, he ⟨y, hy'⟩]
    exact hxy
  exact congrArg Subtype.val (e.injective key)

theorem pullback_support_avoidance {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (y : ↥X') (hy : π y ∉ Z.support) :
    y ∉ (ideal_sheaf_data_comap π Z).support := by
  have h1 : (((Z.comap π).support : TopologicalSpace.Closeds ↥X') : Set ↥X')
      = ⇑π.base ⁻¹' ((Z.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  intro hmem
  have tau_maps_into_o : y ∈ (((Z.comap π).support : TopologicalSpace.Closeds ↥X') : Set ↥X') := hmem
  rw [h1] at tau_maps_into_o
  exact hy tau_maps_into_o

theorem boundary_irreducible_component_lift :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.comp Z.subschemeι T.stratum_inclusion) →
        locally_generated_by_chart T.stratum_inclusion Z T.boundary →
        ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), normalized_blowup π Z →
          ∀ D ∈ T.boundary,
            ∀ C' : Set ↥X',
              is_maximal_irreducible_subset C' (↑(ideal_sheaf_data_ker_of_morphism π Z D).support : Set ↥X') →
              ∃ (η' : ↥X') (C : Set ↥T.scheme),
                C' = closure ({η'} : Set ↥X') ∧
                η' ∉ (ideal_sheaf_data_comap π Z).support ∧
                is_maximal_irreducible_subset C (↑D.support : Set ↥T.scheme) ∧
                ¬ C ⊆ (↑Z.support : Set ↥T.scheme) ∧
                C = closure ({π η'} : Set ↥T.scheme) := by
  intro T hT Z h_bound_26 h_pi_4 X' π hπ D h_c_prime_2 C' hC'
  have h_noetherian_7 : AlgebraicGeometry.IsNoetherian T.scheme := hT.noetherian_scheme_from_condition
  have is_noetherian_2 : AlgebraicGeometry.IsNoetherian X' := noetherian_of_ideal_condition hπ
  have h_locally_noetherian_5 : AlgebraicGeometry.IsLocallyNoetherian X' := inferInstance
  have h_noetherian_8 : TopologicalSpace.NoetherianSpace ↥X' := inferInstance
  obtain ⟨hc_prime_left, w_cover_component, h_third_component_3⟩ := hC'
  have hcont : Continuous (⇑π.base) := π.continuous
  have h_is_closed_support : IsClosed (↑(ideal_sheaf_data_ker_of_morphism π Z D).support : Set ↥X') :=
    (ideal_sheaf_data_ker_of_morphism π Z D).support.2
  have h_set_eq : (↑(ideal_sheaf_data_ker_of_morphism π Z D).support : Set ↥X')
      = closure (⇑π.base ⁻¹'
          ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) :=
    ideal_sheaf_map_support_eq_closure π Z D
  have is_closed_2 : IsClosed C' := by
    have h1 : closure C' = C' :=
      h_third_component_3 (closure C') hc_prime_left.closure subset_closure
        (h_is_closed_support.closure_subset_iff.mpr w_cover_component)
    rw [← h1]
    exact isClosed_closure
  obtain ⟨η', hgen⟩ := QuasiSober.sober hc_prime_left is_closed_2
  have closure_eq_target : closure ({η'} : Set ↥X') = C' := hgen
  obtain ⟨O, is_open_union, h_identity_fixes_period, h_dim_result⟩ :=
    noetherian_maximal_irreducible_open_separation (↑(ideal_sheaf_data_ker_of_morphism π Z D).support : Set ↥X')
      h_is_closed_support C' hc_prime_left w_cover_component h_third_component_3
  obtain ⟨w, h_w_bound, w_in_s⟩ := h_identity_fixes_period
  have h_w_ne_zero : w ∈ closure (⇑π.base ⁻¹'
      ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) := by
    rw [← h_set_eq]; exact w_in_s
  obtain ⟨a, h_aeval_integral, h_succ_le_pow_two⟩ := mem_closure_iff.mp h_w_ne_zero O is_open_union h_w_bound
  have h_a_plus_one_le_2 : (⇑π.base) a
      ∈ ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)) := h_succ_le_pow_two
  have haS : a ∈ (↑(ideal_sheaf_data_ker_of_morphism π Z D).support : Set ↥X') := by
    rw [h_set_eq]
    exact subset_closure h_succ_le_pow_two
  have h_a_in_c_prime : a ∈ C' := h_dim_result ⟨h_aeval_integral, haS⟩
  have hVopen : IsOpen ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') :=
    (π ⁻¹ᵁ Z.support.compl).isOpen
  have vars_subset_v : a ∈ ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') := h_a_plus_one_le_2.2
  have eta_prime_in_open : η' ∈ ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') := by
    have h1 : a ∈ closure ({η'} : Set ↥X') := by rw [closure_eq_target]; exact h_a_in_c_prime
    obtain ⟨z, hzV, hz⟩ := mem_closure_iff.mp h1 _ hVopen vars_subset_v
    have hz' : z = η' := hz
    rwa [hz'] at hzV
  have eta_not_in_support : (⇑π.base) η' ∉ (↑Z.support : Set ↥T.scheme) := eta_prime_in_open
  have h_eta_prime_support : η' ∈ (↑(ideal_sheaf_data_ker_of_morphism π Z D).support : Set ↥X') := by
    refine w_cover_component ?_
    rw [← closure_eq_target]
    exact subset_closure rfl
  have base_eta_support : (⇑π.base) η' ∈ (↑D.support : Set ↥T.scheme) := by
    have h2 : η' ∈ closure (⇑π.base ⁻¹'
        ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) := by
      rw [← h_set_eq]; exact h_eta_prime_support
    have h3 : closure (⇑π.base ⁻¹'
          ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)))
        ⊆ ⇑π.base ⁻¹' (↑D.support : Set ↥T.scheme) :=
      closure_minimal (Set.preimage_mono Set.sdiff_subset)
        (IsClosed.preimage hcont D.support.2)
    exact h3 h2
  have irreducible_map : IsIrreducible (closure ({((⇑π.base) η')} : Set ↥T.scheme)) :=
    isIrreducible_singleton.closure
  have h_c_subset_support : closure ({((⇑π.base) η')} : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr base_eta_support) D.support.2
  have weight_bound_2 : ∀ C₂ : Set ↥T.scheme, IsIrreducible C₂ →
      closure ({((⇑π.base) η')} : Set ↥T.scheme) ⊆ C₂ →
      C₂ ⊆ (↑D.support : Set ↥T.scheme) →
      C₂ = closure ({((⇑π.base) η')} : Set ↥T.scheme) := by
    intro C₂ h_c2 h_coeff_bound_17 h_intro_24
    obtain ⟨ξ, h_sober⟩ := QuasiSober.sober h_c2.closure isClosed_closure
    have h_adic_bound_2 : closure ({ξ} : Set ↥T.scheme) = closure C₂ := h_sober
    have h_in_support_3 : ξ ∈ (↑D.support : Set ↥T.scheme) := by
      have h4 : ξ ∈ closure C₂ := by rw [← h_adic_bound_2]; exact subset_closure rfl
      exact (closure_minimal h_intro_24 D.support.2) h4
    have hspec : (⇑π.base) η' ∈ closure ({ξ} : Set ↥T.scheme) := by
      rw [h_adic_bound_2]
      exact subset_closure (h_coeff_bound_17 (subset_closure rfl))
    have xi_not_in_support : ξ ∉ (↑Z.support : Set ↥T.scheme) := by
      intro hmem
      exact eta_not_in_support ((closure_minimal (Set.singleton_subset_iff.mpr hmem) Z.support.2) hspec)
    obtain ⟨x, hx1, hx2⟩ :=
      scheme_closure_point_lift π Z hπ ξ xi_not_in_support η' eta_not_in_support hspec
    have j_inv_variant_div : (⇑π.base) x = ξ := hx1
    have vec_in_lifted_ideal : (⇑π.base) x
        ∈ ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)) := by
      rw [j_inv_variant_div]
      exact ⟨h_in_support_3, xi_not_in_support⟩
    have hxS : x ∈ (↑(ideal_sheaf_data_ker_of_morphism π Z D).support : Set ↥X') := by
      rw [h_set_eq]
      exact subset_closure vec_in_lifted_ideal
    have h_closure_subset : closure ({x} : Set ↥X') ⊆ (↑(ideal_sheaf_data_ker_of_morphism π Z D).support : Set ↥X') :=
      closure_minimal (Set.singleton_subset_iff.mpr hxS) h_is_closed_support
    have h_ball_subset_7 : C' ⊆ closure ({x} : Set ↥X') := by
      rw [← closure_eq_target]
      exact closure_minimal (Set.singleton_subset_iff.mpr hx2) isClosed_closure
    have heq : closure ({x} : Set ↥X') = C' :=
      h_third_component_3 (closure ({x} : Set ↥X')) isIrreducible_singleton.closure h_ball_subset_7 h_closure_subset
    have h_c_prime : x ∈ closure ({η'} : Set ↥X') := by
      rw [closure_eq_target, ← heq]
      exact subset_closure rfl
    have h_zero_locus_prop : (⇑π.base) x ∈ closure (⇑π.base '' ({η'} : Set ↥X')) :=
      image_closure_subset_closure_image hcont ⟨x, h_c_prime, rfl⟩
    rw [Set.image_singleton] at h_zero_locus_prop
    have h_mem_closure_3 : ξ ∈ closure ({((⇑π.base) η')} : Set ↥T.scheme) := by
      rw [← j_inv_variant_div]; exact h_zero_locus_prop
    refine Set.Subset.antisymm ?_ h_coeff_bound_17
    refine subset_trans subset_closure ?_
    rw [← h_adic_bound_2]
    exact closure_minimal (Set.singleton_subset_iff.mpr h_mem_closure_3) isClosed_closure
  have hcomp : is_maximal_irreducible_subset (closure ({((⇑π.base) η')} : Set ↥T.scheme))
      (↑D.support : Set ↥T.scheme) := ⟨irreducible_map, h_c_subset_support, weight_bound_2⟩
  refine ⟨η', closure ({((⇑π.base) η')} : Set ↥T.scheme), closure_eq_target.symm,
    pullback_support_avoidance π Z η' eta_not_in_support, hcomp, ?_, rfl⟩
  intro hsub
  exact eta_not_in_support (hsub (subset_closure rfl))

end ideal_sheaf_smooth_resolution

end
