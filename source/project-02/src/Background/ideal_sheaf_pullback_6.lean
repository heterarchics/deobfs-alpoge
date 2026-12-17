import Mathlib
import Background.blowup_factorization
import Background.noetherian_preservation
import Background.stalk_ideal_germ
import Background.flat_map_irreducible_comp
import Background.flat_generalizing_map
import Background.ideal_sheaf_localization
import Background.closed_immersion_pullback
import Background.ideal_sheaf_cover_invariants
import Background.pullback_torsion_data
import Background.monomial_ideal_ordering
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.noetherian_scheme_chain

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem ideal_sheaf_data_sup_comap {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u} (s : Finset ι)
    (F : ι → Y.IdealSheafData) :
    (⨆ i ∈ s, F i).comap f = ⨆ i ∈ s, (F i).comap f := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have h1 : (⨆ i ∈ (∅ : Finset ι), F i) = ⊥ := by simp
    have h2 : (⨆ i ∈ (∅ : Finset ι), (F i).comap f) = ⊥ := by simp
    rw [h1, h2]
    rw [Scheme.IdealSheafData.comap_bot]
  · intro a t _ ih
    rw [Finset.iSup_insert, Finset.iSup_insert,
      AlgebraicGeometry.Scheme.IdealSheafData.comap_sup, ih]

private theorem ideal_sheaf_data_fin_sup_comap {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    (s : Finset (Fin n)) (F : Fin n → Y.IdealSheafData) :
    (⨆ i ∈ s, F i).comap f = ⨆ i ∈ s, (F i).comap f :=
  (Scheme.IdealSheafData.map_gc f).l_iSup₂

private theorem boundary_pullback_get (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin T.boundary.length) :
    (T.pullback_of_structure Y k' q g).boundary.get (pullback_boundary_index_cast T Y k' q g j)
      = (T.boundary.get j).comap g := by
  have h : (T.pullback_of_structure Y k' q g).boundary.get (pullback_boundary_index_cast T Y k' q g j)
      = (T.boundary.map fun D => D.comap g).get
          (Fin.cast (torsion_data.pullback_boundary_length_preserved T Y k' q g).symm j) := rfl
  rw [h]
  simp only [List.get_eq_getElem, List.getElem_map]
  rfl

theorem boundary_pullback_finset_image (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    sup_ideal_from_list (T.pullback_of_structure Y k' q g).boundary (J.image (pullback_boundary_index_cast T Y k' q g)) =
      (sup_ideal_from_list T.boundary J).comap g := by
  rw [sup_ideal_from_list_unfold, sup_ideal_from_list_unfold, ideal_sheaf_data_fin_sup_comap]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j' => iSup_le fun hj' => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [boundary_pullback_get]
    exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
  · refine iSup_le fun j => iSup_le fun hj => ?_
    rw [← boundary_pullback_get T Y k' q g j]
    exact le_iSup_of_le (pullback_boundary_index_cast T Y k' q g j)
      (le_iSup_of_le (Finset.mem_image_of_mem _ hj) le_rfl)

theorem boundary_pullback_support_eq_preimage (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    (↑(sup_ideal_from_list (T.pullback_of_structure Y k' q g).boundary
          (J.image (pullback_boundary_index_cast T Y k' q g))).support :
        Set ↥(T.pullback_of_structure Y k' q g).scheme) =
      ⇑g ⁻¹' (↑(sup_ideal_from_list T.boundary J).support : Set ↥T.scheme) := by
  have h : sup_ideal_from_list (T.pullback_of_structure Y k' q g).boundary (J.image (pullback_boundary_index_cast T Y k' q g))
      = (sup_ideal_from_list T.boundary J).comap g := boundary_pullback_finset_image T Y k' q g J
  have h2 : (↑((sup_ideal_from_list T.boundary J).comap g).support : Set ↥Y)
      = ⇑g ⁻¹' (↑(sup_ideal_from_list T.boundary J).support : Set ↥T.scheme) :=
    support_comap_eq_preimage g (sup_ideal_from_list T.boundary J)
  rw [h]
  exact h2

theorem boundary_pullback_membership_iff (T : torsion_data.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y) :
    C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary (J.image (pullback_boundary_index_cast T Y k' q g)) ↔
      is_maximal_irreducible_subset C' (⇑g ⁻¹' (↑(sup_ideal_from_list T.boundary J).support : Set ↥T.scheme)) := by
  have h1 := ideal_sheaf_data_membership_iff_maximal_irreducible (T.pullback_of_structure Y k' q g).boundary
      (J.image (pullback_boundary_index_cast T Y k' q g)) C'
  rw [boundary_pullback_support_eq_preimage T Y k' q g J] at h1
  exact h1

theorem is_maximal_irreducible_subset.is_closed_step_in_domain {Y : Scheme.{u}} {C S : Set ↥Y} (h : is_maximal_irreducible_subset C S)
    (hS : IsClosed S) : IsClosed C := by
  have h' : IsIrreducible C ∧ C ⊆ S ∧
      ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C := h
  obtain ⟨hirr, hCS, hmax⟩ := h'
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : closure C = C :=
    hmax (closure C) hirr.closure subset_closure (hS.closure_subset_iff.mpr hCS)
  exact closure_eq_iff_isClosed.mp nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat

theorem is_maximal_irreducible_subset.specializes_to_closed_has_generic_point {Y : Scheme.{u}} {C S : Set ↥Y}
    (h : is_maximal_irreducible_subset C S) (hS : IsClosed S) :
    ∃ ξ : ↥Y, IsGenericPoint ξ C := by
  obtain ⟨hirr, hsub, hmax⟩ := h
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : closure C = C :=
    hmax (closure C) hirr.closure subset_closure (hS.closure_subset_iff.mpr hsub)
  have h_max_is_closed : IsClosed C := closure_eq_iff_isClosed.mp nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  exact QuasiSober.sober hirr h_max_is_closed

private theorem union_of_chain_preirreducible_is_preirreducible {α : Type u} [TopologicalSpace α]
    (c : Set (Set α)) (hcc : IsChain (· ⊆ ·) c)
    (hirr : ∀ t ∈ c, IsPreirreducible t) : IsPreirreducible (⋃₀ c) := by
  intro u v hu frame_derivative_formula coord_ne_zero y_ne_zero_2
  obtain ⟨x, hxU, hxu⟩ := coord_ne_zero
  obtain ⟨y, hyU, hyv⟩ := y_ne_zero_2
  obtain ⟨t₁, h_mem_sunion_3, h_mem_sunion⟩ := Set.mem_sUnion.mp hxU
  obtain ⟨t₂, h_mem_sunion_2, h_t2_mem_sunion⟩ := Set.mem_sUnion.mp hyU
  rcases eq_or_ne t₁ t₂ with rfl | kernel_nonzero
  · obtain ⟨z, hzt, irr_conclusion⟩ := hirr t₁ h_mem_sunion_3 u v hu frame_derivative_formula ⟨x, h_mem_sunion, hxu⟩ ⟨y, h_t2_mem_sunion, hyv⟩
    exact ⟨z, Set.mem_sUnion.mpr ⟨t₁, h_mem_sunion_3, hzt⟩, irr_conclusion⟩
  · rcases hcc h_mem_sunion_3 h_mem_sunion_2 kernel_nonzero with h | h
    · obtain ⟨z, hzt, irr_conclusion⟩ := hirr t₂ h_mem_sunion_2 u v hu frame_derivative_formula ⟨x, h h_mem_sunion, hxu⟩ ⟨y, h_t2_mem_sunion, hyv⟩
      exact ⟨z, Set.mem_sUnion.mpr ⟨t₂, h_mem_sunion_2, hzt⟩, irr_conclusion⟩
    · obtain ⟨z, hzt, irr_conclusion⟩ := hirr t₁ h_mem_sunion_3 u v hu frame_derivative_formula ⟨x, h_mem_sunion, hxu⟩ ⟨y, h h_t2_mem_sunion, hyv⟩
      exact ⟨z, Set.mem_sUnion.mpr ⟨t₁, h_mem_sunion_3, hzt⟩, irr_conclusion⟩

theorem irreducible_subset_specializes {Y : Scheme.{u}} (S A : Set ↥Y) (hA : IsIrreducible A)
    (analytic_bound : A ⊆ S) :
    ∃ C : Set ↥Y, is_maximal_irreducible_subset C S ∧ A ⊆ C := by
  have hchain : ∀ c ⊆ {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S}, IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ ub ∈ {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S}, ∀ s ∈ c, s ⊆ ub := by
    intro c imag_lower_bound hcc derivation_valuation_transfer_from_hypotheses
    obtain ⟨t, htc⟩ := derivation_valuation_transfer_from_hypotheses
    have kernel_nonzero : (⋃₀ c).Nonempty := by
      obtain ⟨x, hx⟩ := (imag_lower_bound htc).1.1
      exact ⟨x, Set.mem_sUnion.mpr ⟨t, htc, hx⟩⟩
    refine ⟨⋃₀ c, ⟨⟨kernel_nonzero, union_of_chain_preirreducible_is_preirreducible c hcc
        fun s hs => (imag_lower_bound hs).1.2⟩, Set.sUnion_subset fun s hs => (imag_lower_bound hs).2⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
  obtain ⟨C, hAC, hmax⟩ :=
    zorn_subset_nonempty {C : Set ↥Y | IsIrreducible C ∧ C ⊆ S} hchain A ⟨hA, analytic_bound⟩
  have hmem : IsIrreducible C ∧ C ⊆ S := hmax.1
  refine ⟨C, ⟨hmem.1, hmem.2, ?_⟩, hAC⟩
  intro C' hC' c0_j_bound h_minimality_cond
  exact subset_antisymm (hmax.2 ⟨hC', h_minimality_cond⟩ c0_j_bound) c0_j_bound

theorem is_maximal_irreducible_subset.continuous_generic_point_closure_image {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hg : GeneralizingMap (fun y : ↥Y => g y)) {S : Set ↥X} (hS : IsClosed S) {C' : Set ↥Y}
    (hC' : is_maximal_irreducible_subset C' (⇑g ⁻¹' S)) {index_map_2 : ↥Y} (neg_varpi_le_xi : IsGenericPoint index_map_2 C') :
    is_maximal_irreducible_subset (closure {g index_map_2}) S ∧ Set.MapsTo (⇑g) C' (closure {g index_map_2}) := by
  have h_irreducible_and_subset : IsIrreducible C' ∧ C' ⊆ ⇑g ⁻¹' S ∧
      ∀ D : Set ↥Y, IsIrreducible D → C' ⊆ D → D ⊆ ⇑g ⁻¹' S → D = C' := hC'
  obtain ⟨-, hsub, hmax⟩ := h_irreducible_and_subset
  have h_closure_eq : closure ({index_map_2} : Set ↥Y) = C' := neg_varpi_le_xi
  have hcont : Continuous (fun y : ↥Y => g y) := g.continuous
  have h_zero_locus_prop : ∀ z w : ↥Y, z ∈ closure ({w} : Set ↥Y) → g z ∈ closure ({g w} : Set ↥X) := by
    intro z w hz
    have h2 : (fun y : ↥Y => g y) '' closure ({w} : Set ↥Y)
        ⊆ closure ((fun y : ↥Y => g y) '' ({w} : Set ↥Y)) :=
      image_closure_subset_closure_image hcont
    have h3 : g z ∈ closure ((fun y : ↥Y => g y) '' ({w} : Set ↥Y)) := h2 ⟨z, hz, rfl⟩
    rwa [Set.image_singleton] at h3
  have h_mem_c_prime : index_map_2 ∈ C' := by
    rw [← h_closure_eq]
    exact subset_closure rfl
  have h_bound_instance : g index_map_2 ∈ S := hsub h_mem_c_prime
  have support_subset_erase : closure ({g index_map_2} : Set ↥X) ⊆ S :=
    hS.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h_bound_instance)
  have h_irred_component : IsIrreducible (closure ({g index_map_2} : Set ↥X)) := isIrreducible_singleton.closure
  have hmaps : Set.MapsTo (⇑g) C' (closure ({g index_map_2} : Set ↥X)) := by
    intro y hy
    refine h_zero_locus_prop y index_map_2 ?_
    rw [h_closure_eq]
    exact hy
  have h_aux_7 : IsIrreducible (closure ({g index_map_2} : Set ↥X)) ∧
      closure ({g index_map_2} : Set ↥X) ⊆ S ∧
      ∀ E : Set ↥X, IsIrreducible E → closure ({g index_map_2} : Set ↥X) ⊆ E → E ⊆ S →
        E = closure ({g index_map_2} : Set ↥X) := by
    refine ⟨h_irred_component, support_subset_erase, ?_⟩
    intro E hE hDE h_intro_103
    obtain ⟨η, hη⟩ := QuasiSober.sober hE.closure (isClosed_closure (s := E))
    have eta_eq_indicator : closure ({η} : Set ↥X) = closure E := hη
    have g_mem_e : g index_map_2 ∈ E := hDE (subset_closure rfl)
    have h_eval_zero_3 : (η : ↥X) ⤳ g index_map_2 := by
      refine specializes_iff_mem_closure.mpr ?_
      rw [eta_eq_indicator]
      exact subset_closure g_mem_e
    obtain ⟨ring_hom_comp_2, hspec, h_remainder_15⟩ := hg h_eval_zero_3
    have g_eq_eta : g ring_hom_comp_2 = η := h_remainder_15
    have h_substitution_equiv_2 : index_map_2 ∈ closure ({ring_hom_comp_2} : Set ↥Y) := specializes_iff_mem_closure.mp hspec
    have closure_subset_2 : closure E ⊆ S := hS.closure_subset_iff.mpr h_intro_103
    have h_ball_subset_7 : closure ({ring_hom_comp_2} : Set ↥Y) ⊆ ⇑g ⁻¹' S := by
      intro z hz
      have h3 : g z ∈ closure ({g ring_hom_comp_2} : Set ↥X) := h_zero_locus_prop z ring_hom_comp_2 hz
      rw [g_eq_eta, eta_eq_indicator] at h3
      exact closure_subset_2 h3
    have h_ball_subset_6 : C' ⊆ closure ({ring_hom_comp_2} : Set ↥Y) := by
      rw [← h_closure_eq]
      exact closure_minimal (Set.singleton_subset_iff.mpr h_substitution_equiv_2) isClosed_closure
    have heq : closure ({ring_hom_comp_2} : Set ↥Y) = C' :=
      hmax (closure ({ring_hom_comp_2} : Set ↥Y)) isIrreducible_singleton.closure h_ball_subset_6 h_ball_subset_7
    have mem_c_prime : ring_hom_comp_2 ∈ C' := by
      rw [← heq]
      exact subset_closure rfl
    have eta_exists : η ∈ closure ({g index_map_2} : Set ↥X) := by
      have h4 := hmaps mem_c_prime
      rwa [g_eq_eta] at h4
    have h_morphism_eval : closure E ⊆ closure ({g index_map_2} : Set ↥X) := by
      rw [← eta_eq_indicator]
      exact closure_minimal (Set.singleton_subset_iff.mpr eta_exists) isClosed_closure
    exact Set.Subset.antisymm (Set.Subset.trans subset_closure h_morphism_eval) hDE
  exact ⟨h_aux_7, hmaps⟩

theorem lift_specialization_through_generalizing_map {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hg : GeneralizingMap (fun y : ↥Y => g y)) {S : Set ↥X} (hS : IsClosed S) {C : Set ↥X}
    (hC : is_maximal_irreducible_subset C S) (y : ↥Y) (hy : g y ∈ C) :
    ∃ C' : Set ↥Y, is_maximal_irreducible_subset C' (⇑g ⁻¹' S) ∧ y ∈ C' ∧ Set.MapsTo (⇑g) C' C ∧
      ∀ (index_map_2 : ↥Y) (ξ : ↥X), IsGenericPoint index_map_2 C' → IsGenericPoint ξ C → g index_map_2 = ξ := by
  classical
  have hcont : Continuous (⇑g : ↥Y → ↥X) := g.continuous
  have quadratic_form_decomp : IsClosed (⇑g ⁻¹' S) := IsClosed.preimage hcont hS
  obtain ⟨ξ, hξ⟩ := is_maximal_irreducible_subset.specializes_to_closed_has_generic_point hC hS
  have h_deriv_at_slope : closure ({ξ} : Set ↥X) = C := hξ
  obtain ⟨-, hCS, weight_bound_2⟩ := hC
  have h_is_algebraic_2 : g y ∈ closure ({ξ} : Set ↥X) := by
    rw [h_deriv_at_slope]; exact hy
  have hspec : ξ ⤳ g y := specializes_iff_mem_closure.mpr h_is_algebraic_2
  obtain ⟨y₀, hg_spec, h_y_exists⟩ := hg hspec
  have g_y0_eq_xi : g y₀ = ξ := h_y_exists
  have y_in_invertible_opens : y ∈ closure ({y₀} : Set ↥Y) := specializes_iff_mem_closure.mp hg_spec
  have h_mem_closure_3 : ξ ∈ C := by
    have h0 : ξ ∈ ({ξ} : Set ↥X) := Set.mem_singleton_iff.mpr rfl
    have h1 := subset_closure h0
    rwa [h_deriv_at_slope] at h1
  have h_y_in_preimage : y₀ ∈ ⇑g ⁻¹' S := by
    have h2 : g y₀ ∈ S := by rw [g_y0_eq_xi]; exact hCS h_mem_closure_3
    exact h2
  have hsub : closure ({y₀} : Set ↥Y) ⊆ ⇑g ⁻¹' S :=
    closure_minimal (Set.singleton_subset_iff.mpr h_y_in_preimage) quadratic_form_decomp
  obtain ⟨C', hC', h_adjoint_eq⟩ :=
    irreducible_subset_specializes (⇑g ⁻¹' S) (closure ({y₀} : Set ↥Y))
      (IsIrreducible.closure isIrreducible_singleton) hsub
  have h_y0_in_c_prime : y₀ ∈ C' := by
    have h3 : y₀ ∈ ({y₀} : Set ↥Y) := Set.mem_singleton_iff.mpr rfl
    exact h_adjoint_eq (subset_closure h3)
  have key : ∀ ζ : ↥Y, IsGenericPoint ζ C' → closure ({g ζ} : Set ↥X) = C := by
    intro ζ hζ
    obtain ⟨hcomp, -⟩ := is_maximal_irreducible_subset.continuous_generic_point_closure_image g hg hS hC' hζ
    obtain ⟨h_irreducible_image_2, h_ball_subset_7, -⟩ := hcomp
    have closure_eq_2 : closure ({ζ} : Set ↥Y) = C' := hζ
    have h4 : y₀ ∈ closure ({ζ} : Set ↥Y) := by rw [closure_eq_2]; exact h_y0_in_c_prime
    have reduction_coordinate_height_dichotomy := image_closure_subset_closure_image hcont (Set.mem_image_of_mem (⇑g) h4)
    rw [Set.image_singleton] at reduction_coordinate_height_dichotomy
    rw [g_y0_eq_xi] at reduction_coordinate_height_dichotomy
    have h_c_subset_support : C ⊆ closure ({g ζ} : Set ↥X) := by
      rw [← h_deriv_at_slope]
      exact closure_minimal (Set.singleton_subset_iff.mpr reduction_coordinate_height_dichotomy) isClosed_closure
    exact weight_bound_2 (closure ({g ζ} : Set ↥X)) h_irreducible_image_2 h_c_subset_support h_ball_subset_7
  obtain ⟨h_q, h_46⟩ := is_maximal_irreducible_subset.specializes_to_closed_has_generic_point hC' quadratic_form_decomp
  have h_maps_to_2 : Set.MapsTo (⇑g) C' C := by
    have h7 := (is_maximal_irreducible_subset.continuous_generic_point_closure_image g hg hS hC' h_46).2
    rwa [key h_q h_46] at h7
  refine ⟨C', hC', h_adjoint_eq y_in_invertible_opens, h_maps_to_2, ?_⟩
  intro ζ ξ₂ h_span_relation_cone h_sober
  have z_sub_x_ne_zero : closure ({g ζ} : Set ↥X) = C := key ζ h_span_relation_cone
  have h_sub_ne_zero : closure ({ξ₂} : Set ↥X) = C := h_sober
  have hm1 : g ζ ∈ closure ({ξ₂} : Set ↥X) := by
    rw [h_sub_ne_zero, ← z_sub_x_ne_zero]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  have exponential_inverse_for_level_two : ξ₂ ∈ closure ({g ζ} : Set ↥X) := by
    rw [z_sub_x_ne_zero, ← h_sub_ne_zero]
    exact subset_closure (Set.mem_singleton_iff.mpr rfl)
  exact ((specializes_iff_mem_closure.mpr exponential_inverse_for_level_two).antisymm
    (specializes_iff_mem_closure.mpr hm1)).eq

private theorem ideal_sheaf_comap_subscheme_pullback_exists {X Y : Scheme.{u}} (W : X.IdealSheafData)
    (g : Y ⟶ X) :
    ∃ c : (W.comap g).subscheme ⟶ W.subscheme,
      IsPullback c (W.comap g).subschemeι W.subschemeι g := by
  obtain ⟨e, he⟩ : ∃ e : (W.comap g).subscheme ≅ Limits.pullback g W.subschemeι,
      e.hom ≫ Limits.pullback.fst g W.subschemeι = (W.comap g).subschemeι :=
    ⟨W.comapIso g, W.comapIso_hom_fst g⟩
  refine ⟨e.hom ≫ Limits.pullback.snd g W.subschemeι, ?_⟩
  have hsq : (W.comap g).subschemeι ≫ g
      = (e.hom ≫ Limits.pullback.snd g W.subschemeι) ≫ W.subschemeι := by
    rw [← he]
    simp only [Category.assoc, Limits.pullback.condition]
  exact (IsPullback.of_iso_pullback ⟨hsq⟩ e he rfl).flip

def ideal_sheaf_comap_subscheme_morphism {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    (W.comap g).subscheme ⟶ W.subscheme :=
  (ideal_sheaf_comap_subscheme_pullback_exists W g).choose

theorem ideal_sheaf_comap_subscheme_morphism_is_pullback {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    IsPullback (ideal_sheaf_comap_subscheme_morphism W g) (W.comap g).subschemeι W.subschemeι g :=
  (ideal_sheaf_comap_subscheme_pullback_exists W g).choose_spec

theorem ideal_sheaf_comap_subscheme_morphism_commutes {X Y : Scheme.{u}} (W : X.IdealSheafData) (g : Y ⟶ X) :
    ideal_sheaf_comap_subscheme_morphism W g ≫ W.subschemeι = (W.comap g).subschemeι ≫ g :=
  (ideal_sheaf_comap_subscheme_morphism_is_pullback W g).w

theorem boundary_pullback_maps_to_boundary (T : torsion_data.{u}) (_hT : T.good_hypotheses)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (h_good_hyp : (T.pullback_of_structure Y k' q g).good_hypotheses)
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y)
    (hC' : C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary
      (J.image (pullback_boundary_index_cast T Y k' q g))) :
    ∃ C ∈ maximal_irreducible_components T.boundary J,
      Set.MapsTo (⇑g) C' C ∧
        ∀ (index_map_2 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint index_map_2 C' → IsGenericPoint ξ C → g index_map_2 = ξ := by
  have hg : GeneralizingMap (fun y : ↥Y => g y) :=
    AlgebraicGeometry.Flat.generalizingMap (f := g)
  have hS : IsClosed (↑(sup_ideal_from_list T.boundary J).support : Set ↥T.scheme) :=
    (sup_ideal_from_list T.boundary J).support.2
  have hcomp : is_maximal_irreducible_subset C'
      (⇑g ⁻¹' (↑(sup_ideal_from_list T.boundary J).support : Set ↥T.scheme)) :=
    (boundary_pullback_membership_iff T Y k' q g J C').mp hC'
  have hS' : IsClosed (⇑g ⁻¹' (↑(sup_ideal_from_list T.boundary J).support : Set ↥T.scheme)) :=
    hS.preimage g.continuous
  obtain ⟨poly_family, h_aeval_eq_8⟩ := is_maximal_irreducible_subset.specializes_to_closed_has_generic_point hcomp hS'
  obtain ⟨h_image_in_r, hmaps⟩ := is_maximal_irreducible_subset.continuous_generic_point_closure_image g hg hS hcomp h_aeval_eq_8
  refine ⟨closure ({g poly_family} : Set ↥T.scheme),
    (ideal_sheaf_data_membership_iff_maximal_irreducible T.boundary J (closure ({g poly_family} : Set ↥T.scheme))).mpr h_image_in_r, hmaps, ?_⟩
  intro index_map_2 ξ neg_varpi_le_xi hξ
  have h1 : index_map_2 = poly_family := neg_varpi_le_xi.eq h_aeval_eq_8
  have h2 : IsGenericPoint (g poly_family) (closure ({g poly_family} : Set ↥T.scheme)) := rfl
  rw [h1]
  exact h2.eq hξ

theorem boundary_lift_through_flat_map (T : torsion_data.{u}) (_hT : T.good_hypotheses)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (h_good_hyp : (T.pullback_of_structure Y k' q g).good_hypotheses)
    (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme)
    (hC : C ∈ maximal_irreducible_components T.boundary J) (y : ↥Y) (hy : g y ∈ C) :
    ∃ C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary
        (J.image (pullback_boundary_index_cast T Y k' q g)),
      y ∈ C' ∧
        ∀ (index_map_2 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint index_map_2 C' → IsGenericPoint ξ C → g index_map_2 = ξ := by
  classical
  have hg : GeneralizingMap (fun z : ↥Y => g z) := by
    apply AlgebraicGeometry.Flat.generalizingMap
  have hS : IsClosed (↑(sup_ideal_from_list T.boundary J).support : Set ↥T.scheme) :=
    (sup_ideal_from_list T.boundary J).support.2
  have valuation_compat_4 : is_maximal_irreducible_subset C (↑(sup_ideal_from_list T.boundary J).support : Set ↥T.scheme) :=
    (ideal_sheaf_data_membership_iff_maximal_irreducible T.boundary J C).mp hC
  obtain ⟨C', h_maximal_irred, h_intro_var_51, hmaps, hgen⟩ :=
    lift_specialization_through_generalizing_map g hg hS valuation_compat_4 y hy
  exact ⟨C', (boundary_pullback_membership_iff T Y k' q g J C').mpr h_maximal_irred, h_intro_var_51, hgen⟩

private def ideal_sheaf_data_open_subscheme {X : Scheme.{u}} (W : X.IdealSheafData) (A : Set ↥X)
    (h : IsOpen (⇑W.subschemeι ⁻¹' A)) : W.subscheme.Opens :=
  ⟨⇑W.subschemeι ⁻¹' A, h⟩

private theorem quasi_compact_open_composed_closed {Z₁ Z₂ Z₃ : Scheme.{u}} (a : Z₁ ⟶ Z₂)
    (b : Z₂ ⟶ Z₃) [AlgebraicGeometry.IsOpenImmersion a] [AlgebraicGeometry.IsClosedImmersion b]
    (h : TopologicalSpace.NoetherianSpace ↥Z₃) :
    AlgebraicGeometry.QuasiCompact (a ≫ b) :=
  haveI := h
  haveI : TopologicalSpace.NoetherianSpace ↥Z₁ :=
    (((AlgebraicGeometry.Scheme.Hom.isClosedEmbedding b).toIsEmbedding.toIsInducing).comp
      a.isOpenEmbedding.toIsEmbedding.toIsInducing).noetherianSpace
  ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩

private theorem flat_pullback_ker_commutes {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g]
    (W : X.IdealSheafData) (W' : Y.IdealSheafData) (hW : W' = W.comap g)
    (A : Set ↥X) (A' : Set ↥Y) (hA' : A' = ⇑g ⁻¹' A)
    (hA : IsOpen (⇑W.subschemeι ⁻¹' A))
    (hqc : AlgebraicGeometry.QuasiCompact ((ideal_sheaf_data_open_subscheme W A hA).ι ≫ W.subschemeι)) :
    ∃ h' : IsOpen (⇑W'.subschemeι ⁻¹' A'),
      (Scheme.Hom.ker ((ideal_sheaf_data_open_subscheme W A hA).ι ≫ W.subschemeι)).comap g =
        Scheme.Hom.ker ((ideal_sheaf_data_open_subscheme W' A' h').ι ≫ W'.subschemeι) := by
  subst hW
  subst hA'
  have := hqc
  have hbase : ∀ x : ↥(W.comap g).subscheme,
      W.subschemeι (ideal_sheaf_comap_subscheme_morphism W g x) = g ((W.comap g).subschemeι x) := by
    intro x
    exact congrArg (fun m : (W.comap g).subscheme ⟶ X => m x) (ideal_sheaf_comap_subscheme_morphism_commutes W g)
  have h_set_eq_singleton : ⇑(W.comap g).subschemeι ⁻¹' (⇑g ⁻¹' A)
      = ⇑(ideal_sheaf_comap_subscheme_morphism W g) ⁻¹' (⇑W.subschemeι ⁻¹' A) := by
    ext x
    simp only [Set.mem_preimage]
    rw [hbase x]
  have hopen : IsOpen (⇑(W.comap g).subschemeι ⁻¹' (⇑g ⁻¹' A)) := by
    rw [h_set_eq_singleton]
    exact hA.preimage (ideal_sheaf_comap_subscheme_morphism W g).continuous
  refine ⟨hopen, ?_⟩
  have hV : ideal_sheaf_data_open_subscheme (W.comap g) (⇑g ⁻¹' A) hopen
      = ideal_sheaf_comap_subscheme_morphism W g ⁻¹ᵁ ideal_sheaf_data_open_subscheme W A hA := by
    apply TopologicalSpace.Opens.ext
    exact h_set_eq_singleton
  rw [hV]
  have h_norm_sq_bound_2 := (AlgebraicGeometry.isPullback_morphismRestrict (ideal_sheaf_comap_subscheme_morphism W g)
    (ideal_sheaf_data_open_subscheme W A hA)).paste_vert (ideal_sheaf_comap_subscheme_morphism_is_pullback W g)
  have := quasi_compact_pullback_desc h_norm_sq_bound_2
  exact (pullback_ker_comap_eq h_norm_sq_bound_2).symm

theorem flat_boundary_ideal_pullback (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (hT' : (T.pullback_of_structure Y k' q g).good_hypotheses)
    (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme))
    (h𝒞 : 𝒞 ⊆ maximal_irreducible_components T.boundary J)
    (base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    ∃ h_is_open_4 : IsOpen (⇑(sup_ideal_from_list (T.pullback_of_structure Y k' q g).boundary
            (J.image (pullback_boundary_index_cast T Y k' q g))).subschemeι ⁻¹'
          ⋃₀ {C' : Set ↥Y | C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary
              (J.image (pullback_boundary_index_cast T Y k' q g)) ∧
            ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
      (ideal_sheaf_data_from_cover T.boundary J 𝒞 base_result_concludes_main_package).comap g =
        ideal_sheaf_data_from_cover (T.pullback_of_structure Y k' q g).boundary
          (J.image (pullback_boundary_index_cast T Y k' q g))
          {C' : Set ↥Y | C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary
              (J.image (pullback_boundary_index_cast T Y k' q g)) ∧
            ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} h_is_open_4 := by
  classical
  have := hT.noetherian_scheme_from_condition
  have hns : TopologicalSpace.NoetherianSpace ↥T.scheme := inferInstance
  have h_is_closed_support : IsClosed (↑(sup_ideal_from_list T.boundary J).support : Set ↥T.scheme) :=
    (sup_ideal_from_list T.boundary J).support.2
  have h_is_closed_3 : IsClosed (⇑g ⁻¹' (↑(sup_ideal_from_list T.boundary J).support : Set ↥T.scheme)) :=
    h_is_closed_support.preimage g.continuous
  have hU : (⋃₀ {C' : Set ↥Y | C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary
        (J.image (pullback_boundary_index_cast T Y k' q g)) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C})
      = ⇑g ⁻¹' ⋃₀ 𝒞 := by
    ext y
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨C', ⟨-, C, c_witness, hmaps⟩, h_intro_var_51⟩
      exact ⟨C, c_witness, hmaps h_intro_var_51⟩
    · rintro ⟨C, c_witness, h_c_exists_3⟩
      obtain ⟨C', h_gen, h_intro_var_51, hgen⟩ :=
        boundary_lift_through_flat_map T hT Y k' q g hT' J C (h𝒞 c_witness) y h_c_exists_3
      obtain ⟨C₀, h_c0_bound, h_bound_118, h_c0⟩ :=
        boundary_pullback_maps_to_boundary T hT Y k' q g hT' J C' h_gen
      obtain ⟨index_map_2, neg_varpi_le_xi⟩ := is_maximal_irreducible_subset.specializes_to_closed_has_generic_point
        ((boundary_pullback_membership_iff T Y k' q g J C').mp h_gen) h_is_closed_3
      obtain ⟨ξ, hξ⟩ := is_maximal_irreducible_subset.specializes_to_closed_has_generic_point
        ((ideal_sheaf_data_membership_iff_maximal_irreducible T.boundary J C).mp (h𝒞 c_witness)) h_is_closed_support
      obtain ⟨poly_family, h_aeval_eq_8⟩ := is_maximal_irreducible_subset.specializes_to_closed_has_generic_point
        ((ideal_sheaf_data_membership_iff_maximal_irreducible T.boundary J C₀).mp h_c0_bound) h_is_closed_support
      have h1 : g index_map_2 = ξ := hgen index_map_2 ξ neg_varpi_le_xi hξ
      have h2 : g index_map_2 = poly_family := h_c0 index_map_2 poly_family neg_varpi_le_xi h_aeval_eq_8
      have xi_comp_inl_eq : closure ({ξ} : Set ↥T.scheme) = C := hξ
      have closure_eq_c0 : closure ({poly_family} : Set ↥T.scheme) = C₀ := h_aeval_eq_8
      have h3 : C₀ = C := by rw [← closure_eq_c0, ← xi_comp_inl_eq, ← h1, ← h2]
      refine ⟨C', ⟨h_gen, C, c_witness, ?_⟩, h_intro_var_51⟩
      rw [← h3]
      exact h_bound_118
  have hqc := quasi_compact_open_composed_closed
    (ideal_sheaf_data_open_subscheme (sup_ideal_from_list T.boundary J) (⋃₀ 𝒞) base_result_concludes_main_package).ι
    (sup_ideal_from_list T.boundary J).subschemeι hns
  obtain ⟨h', existence_of_differentiable_determinant_function⟩ := flat_pullback_ker_commutes g (sup_ideal_from_list T.boundary J)
    (sup_ideal_from_list (T.pullback_of_structure Y k' q g).boundary (J.image (pullback_boundary_index_cast T Y k' q g)))
    (boundary_pullback_finset_image T Y k' q g J) (⋃₀ 𝒞)
    (⋃₀ {C' : Set ↥Y | C' ∈ maximal_irreducible_components (T.pullback_of_structure Y k' q g).boundary
        (J.image (pullback_boundary_index_cast T Y k' q g)) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C})
    hU base_result_concludes_main_package hqc
  exact ⟨h', existence_of_differentiable_determinant_function⟩

def ideal_locally_product_of_boundary (T : torsion_data.{u}) : Prop :=
  ∀ x ∈ ideal_sheaf_vanishing_set T.ideal T.mult, ∃ U : T.scheme.Opens, x ∈ U ∧
    ∃ a : Fin T.boundary.length → ℕ,
      T.ideal.comap U.ι =
        (List.ofFn fun i => (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤

theorem ideal_locally_product_iff (T : torsion_data.{u}) :
    ideal_locally_product_of_boundary T ↔
      ∀ x ∈ ideal_sheaf_vanishing_set T.ideal T.mult, ∃ U : T.scheme.Opens, x ∈ U ∧
        ∃ a : Fin T.boundary.length → ℕ,
          T.ideal.comap U.ι =
            (List.ofFn fun i => (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤ :=
  Iff.rfl

end ideal_sheaf_smooth_resolution

end
