import Mathlib
import Background.blowup_factorization
import Background.noetherian_preservation
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_support
import Background.variable_ideal_rees_algebra
import Background.ideal_sheaf_subscheme
import Background.ideal_sheaf_comap_support_3
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.affine_open_neighborhoods
import Background.irreducible_topology_properties
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.ideal_sheaf_cover_invariants
import Background.scheme_closure_lift
import Background.toroidal_boundary_chart
import Background.ideal_sheaf_sup_decomposition
import Background.boundary_components
import Background.pullback_torsion_data
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem list_map_append_index_ideal_sheaf_smooth_resolution {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (i : ℕ) (hi : i < L.length)
    (hi' : i < (L.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z]).length) :
    (L.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z])[i]'hi'
      = ideal_sheaf_data_ker_of_morphism π Z (L[i]'hi) := by
  have h1 : i < (L.map (ideal_sheaf_data_ker_of_morphism π Z)).length := by
    rw [List.length_map]; exact hi
  exact (List.getElem_append_left h1).trans (List.getElem_map _)

private theorem last_elem_of_extended_list {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (hi' : L.length < (L.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z]).length) :
    (L.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z])[L.length]'hi'
      = ideal_sheaf_data_comap π Z := by
  simp [List.getElem_append_right]

theorem get_mapped_list_at_index {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    (extend_ideal_sheaf_list π Z L).get (extend_ideal_sheaf_list_index_cast π Z L j) = ideal_sheaf_data_ker_of_morphism π Z (L.get j) := by
  simp only [List.get_eq_getElem]
  exact list_map_append_index_ideal_sheaf_smooth_resolution π Z L (j : ℕ) j.isLt _

theorem support_of_intersected_list {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (y : ↥Y) :
    y ∈ (sup_ideal_from_list L J).support ↔ ∀ j ∈ J, y ∈ (L.get j).support := by
  have hsup : ∀ A B : Y.IdealSheafData,
      y ∈ (A ⊔ B).support ↔ y ∈ A.support ∧ y ∈ B.support := by
    intro A B
    rw [Scheme.IdealSheafData.support_sup]
    exact Iff.rfl
  rw [sup_ideal_from_list_unfold]
  induction J using Finset.induction_on with
  | empty =>
      have hbot : (⨆ j ∈ (∅ : Finset (Fin L.length)), L.get j) = ⊥ := by simp
      rw [hbot]
      constructor
      · intro _ j hj
        exact absurd hj (Finset.notMem_empty j)
      · intro _
        rw [mem_support_iff_stalk_le_maximal_ideal, ideal_sheaf_bot_stalk]
        exact bot_le
  | insert a s _ ih =>
      rw [Finset.iSup_insert, hsup, Finset.forall_mem_insert]
      exact and_congr_right fun _ => ih

theorem pullback_support_outside_Z {X X' : Scheme.{u}}
    [IsLocallyNoetherian X'] (π : X' ⟶ X) (Z D : X.IdealSheafData) (x' : ↥X')
    (hx' : π x' ∉ Z.support) :
    x' ∈ (ideal_sheaf_data_ker_of_morphism π Z D).support ↔ π x' ∈ D.support := by
  have hsupp : ((ideal_sheaf_data_ker_of_morphism π Z D).support : Set ↥X') =
      closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X))) :=
    ideal_sheaf_map_support_eq_closure π Z D
  constructor
  · intro hx
    have h1 : x' ∈ closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X))) := by
      have h0 : x' ∈ ((ideal_sheaf_data_ker_of_morphism π Z D).support : Set ↥X') := hx
      rw [hsupp] at h0
      exact h0
    have h2 : closure (⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X)))
        ⊆ ⇑π.base ⁻¹' ((D.support : Set ↥X)) := by
      refine closure_minimal (fun y hy => hy.1) ?_
      exact (Scheme.IdealSheafData.support D).isClosed.preimage π.base.hom.continuous
    exact h2 h1
  · intro hx
    have h3 : x' ∈ ⇑π.base ⁻¹' ((D.support : Set ↥X) \ (Z.support : Set ↥X)) := ⟨hx, hx'⟩
    have h4 := subset_closure h3
    rw [← hsupp] at h4
    exact h4

theorem support_of_mapped_boundary_intersection (T : torsion_data.{u}) (X' : Scheme.{u})
    (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (J : Finset (Fin T.boundary.length)) (x' : ↥X') :
    x' ∈ (sup_ideal_from_list (extend_ideal_sheaf_list π Z T.boundary)
            (Finset.image (extend_ideal_sheaf_list_index_cast π Z T.boundary) J)).support ↔
      ∀ j ∈ J, x' ∈ (ideal_sheaf_data_ker_of_morphism π Z (T.boundary.get j)).support := by
  rw [support_of_intersected_list]
  constructor
  · intro h j hj
    have h1 := h (extend_ideal_sheaf_list_index_cast π Z T.boundary j) (Finset.mem_image_of_mem _ hj)
    rwa [get_mapped_list_at_index] at h1
  · intro h j' hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [get_mapped_list_at_index]
    exact h j hj

private theorem support_mapped_list_eq_image_support {X X' : Scheme.{u}} [IsLocallyNoetherian X']
    (π : X' ⟶ X) (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J : Finset (Fin L.length)) (x' : ↥X') (hx' : π x' ∉ Z.support) :
    x' ∈ (sup_ideal_from_list (extend_ideal_sheaf_list π Z L) (J.image (extend_ideal_sheaf_list_index_cast π Z L))).support ↔
      π x' ∈ (sup_ideal_from_list L J).support := by
  rw [support_of_intersected_list, support_of_intersected_list]
  constructor
  · intro h j hj
    have h1 := h (extend_ideal_sheaf_list_index_cast π Z L j) (Finset.mem_image_of_mem _ hj)
    rw [get_mapped_list_at_index] at h1
    exact (pullback_support_outside_Z π Z (L.get j) x' hx').mp h1
  · intro h j' hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'
    rw [get_mapped_list_at_index]
    exact (pullback_support_outside_Z π Z (L.get j) x' hx').mpr (h j hj)

private theorem generic_point_not_in_special_support
    (T : torsion_data.{u}) (Z : T.scheme.IdealSheafData)
    (ideal_containment_result : locally_generated_by_chart T.stratum_inclusion Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hπ : normalized_blowup π Z)
    [IsLocallyNoetherian X'] [NoetherianSpace ↥X']
    (J : Finset (Fin T.boundary.length)) (C' : Set ↥X')
    (hc_prime_left : IsIrreducible C')
    (w_cover_component : C' ⊆ (↑(sup_ideal_from_list (extend_ideal_sheaf_list π Z T.boundary)
        (J.image (extend_ideal_sheaf_list_index_cast π Z T.boundary))).support : Set ↥X'))
    (h_third_component_3 : ∀ D : Set ↥X', IsIrreducible D → C' ⊆ D →
        D ⊆ (↑(sup_ideal_from_list (extend_ideal_sheaf_list π Z T.boundary)
          (J.image (extend_ideal_sheaf_list_index_cast π Z T.boundary))).support : Set ↥X') → D = C')
    (index_map_2 : ↥X') (neg_varpi_le_xi : IsGenericPoint index_map_2 C') :
    index_map_2 ∉ (ideal_sheaf_data_comap π Z).support := by
  intro hmem
  have h_pi_in_support : π index_map_2 ∈ Z.support := by
    have h0 : index_map_2 ∈ (↑(Z.comap π).support : Set ↥X') := hmem
    rw [comap_support_equals_preimage π Z] at h0
    exact h0
  have h_mem_sup_ideal : index_map_2 ∈ (sup_ideal_from_list (extend_ideal_sheaf_list π Z T.boundary)
      (J.image (extend_ideal_sheaf_list_index_cast π Z T.boundary))).support := w_cover_component neg_varpi_le_xi.mem
  have hpos := property_holds_at_support_point
    T.stratum_inclusion π Z T.boundary hπ ideal_containment_result index_map_2 h_pi_in_support
  obtain ⟨U, h_mem_closed_ball, m, c, a, hinj, hnone, hsome⟩ := hpos
  have hlen : (T.boundary.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z]).length
      = T.boundary.length + 1 := by simp
  have hnlt : T.boundary.length
      < (T.boundary.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z]).length := by
    rw [hlen]; exact Nat.lt_succ_self _
  have h_main_claim :
      (T.boundary.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z])[T.boundary.length]'hnlt
        = ideal_sheaf_data_comap π Z := last_elem_of_extended_list π Z T.boundary hnlt
  have hexists : ∃ t : Fin m, a T.boundary.length = some t := by
    cases hh : a T.boundary.length with
    | none =>
        exfalso
        have h0 := hnone T.boundary.length hnlt hh
        rw [h_main_claim] at h0
        exact vanishing_locus_complement (ideal_sheaf_data_comap π Z) U index_map_2 h_mem_closed_ball h0 hmem
    | some t => exact ⟨t, rfl⟩
  obtain ⟨t₀, t_exists⟩ := hexists
  have log_defect_sum_eq : ideal_sheaf_data_restrict (ideal_sheaf_data_comap π Z) U = c.pullback_ideal {t₀} := by
    have h0 := hsome T.boundary.length hnlt t₀ t_exists
    rwa [h_main_claim] at h0
  have h_forall_j_2 : ∀ j : Fin T.boundary.length, ∃ t : Fin m,
      j ∈ J → (a (j : ℕ) = some t ∧
        ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z (T.boundary.get j)) U = c.pullback_ideal {t}) := by
    intro j
    by_cases hj : j ∈ J
    · have h_j_lt_w : (j : ℕ)
          < (T.boundary.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z]).length := by
        rw [hlen]; exact Nat.lt_succ_of_lt j.isLt
      have h_diag_eq_pow : (T.boundary.map (ideal_sheaf_data_ker_of_morphism π Z)
            ++ [ideal_sheaf_data_comap π Z])[(j : ℕ)]'h_j_lt_w
          = ideal_sheaf_data_ker_of_morphism π Z (T.boundary.get j) := by
        rw [List.get_eq_getElem]
        exact list_map_append_index_ideal_sheaf_smooth_resolution π Z T.boundary (j : ℕ) j.isLt h_j_lt_w
      have h_stalk_ideal_eq_4 : index_map_2 ∈ (ideal_sheaf_data_ker_of_morphism π Z (T.boundary.get j)).support :=
        (support_of_mapped_boundary_intersection T X' π Z J index_map_2).mp h_mem_sup_ideal j hj
      cases hh : a (j : ℕ) with
      | none =>
          exfalso
          have h0 := hnone (j : ℕ) h_j_lt_w hh
          rw [h_diag_eq_pow] at h0
          exact vanishing_locus_complement _ U index_map_2 h_mem_closed_ball h0 h_stalk_ideal_eq_4
      | some t =>
          refine ⟨t, fun _ => ⟨rfl, ?_⟩⟩
          have h0 := hsome (j : ℕ) h_j_lt_w t hh
          rwa [h_diag_eq_pow] at h0
    · exact ⟨t₀, fun h => absurd h hj⟩
  choose h_witness_4 h_chosen_fn using h_forall_j_2
  have t0_not_in_image : t₀ ∉ J.image h_witness_4 := by
    intro hcon
    obtain ⟨j, hj, j_plus_one_le_t⟩ := Finset.mem_image.mp hcon
    have h1 : a (j : ℕ) = some t₀ := by rw [(h_chosen_fn j hj).1, j_plus_one_le_t]
    have h_j_lt_w : (j : ℕ)
        < (T.boundary.map (ideal_sheaf_data_ker_of_morphism π Z) ++ [ideal_sheaf_data_comap π Z]).length := by
      rw [hlen]; exact Nat.lt_succ_of_lt j.isLt
    have h2 := hinj (j : ℕ) h_j_lt_w T.boundary.length hnlt t₀ h1 t_exists
    exact absurd h2 (Nat.ne_of_lt j.isLt)
  have h_convex_bound : ideal_sheaf_data_restrict (sup_ideal_from_list (extend_ideal_sheaf_list π Z T.boundary)
        (J.image (extend_ideal_sheaf_list_index_cast π Z T.boundary))) U
      = ⨆ j' ∈ J.image (extend_ideal_sheaf_list_index_cast π Z T.boundary),
          ideal_sheaf_data_restrict ((extend_ideal_sheaf_list π Z T.boundary).get j') U := by
    rw [sup_ideal_from_list_unfold]
    exact ideal_sheaf_sup_decomposition.evaluation_commutes_with_finset_sup U
      (fun j' => (extend_ideal_sheaf_list π Z T.boundary).get j') _
  have submean_ineq : (⨆ j' ∈ J.image (extend_ideal_sheaf_list_index_cast π Z T.boundary),
          ideal_sheaf_data_restrict ((extend_ideal_sheaf_list π Z T.boundary).get j') U)
      = ⨆ j ∈ J, ideal_sheaf_data_restrict
          ((extend_ideal_sheaf_list π Z T.boundary).get (extend_ideal_sheaf_list_index_cast π Z T.boundary j)) U :=
    Finset.iSup_finset_image
  have h_quadratic_bound_2 : (⨆ j ∈ J, ideal_sheaf_data_restrict
          ((extend_ideal_sheaf_list π Z T.boundary).get (extend_ideal_sheaf_list_index_cast π Z T.boundary j)) U)
      = ⨆ j ∈ J, c.pullback_ideal {h_witness_4 j} := by
    refine iSup_congr fun j => iSup_congr fun hj => ?_
    rw [get_mapped_list_at_index]
    exact (h_chosen_fn j hj).2
  have pullback_ideal_sup : (⨆ j ∈ J, c.pullback_ideal {h_witness_4 j}) = c.pullback_ideal (J.image h_witness_4) := by
    rw [ideal_sheaf_sup_decomposition.finset_sup_decomposition_ideal_sheaf_sup_decomposition_3, Finset.iSup_finset_image]
  have hZU : ideal_sheaf_data_restrict (sup_ideal_from_list (extend_ideal_sheaf_list π Z T.boundary)
        (J.image (extend_ideal_sheaf_list_index_cast π Z T.boundary))) U = c.pullback_ideal (J.image h_witness_4) :=
    h_convex_bound.trans (submean_ineq.trans (h_quadratic_bound_2.trans pullback_ideal_sup))
  obtain ⟨O, is_open_union, h_identity_fixes_period, h_dim_result⟩ := noetherian_maximal_irreducible_open_separation
    ((↑(sup_ideal_from_list (extend_ideal_sheaf_list π Z T.boundary)
        (J.image (extend_ideal_sheaf_list_index_cast π Z T.boundary))).support : Set ↥X'))
    (Scheme.IdealSheafData.support (sup_ideal_from_list (extend_ideal_sheaf_list π Z T.boundary)
      (J.image (extend_ideal_sheaf_list_index_cast π Z T.boundary)))).isClosed C' hc_prime_left w_cover_component h_third_component_3
  have all_in_o : index_map_2 ∈ O := by
    obtain ⟨y, h_key_input, hyA⟩ := h_identity_fixes_period
    exact (neg_varpi_le_xi.mem_open_set_iff is_open_union).mpr ⟨y, h_dim_result ⟨h_key_input, hyA⟩, h_key_input⟩
  obtain ⟨V, h_intro_var_31, h_approx_bound_11⟩ :=
    AlgebraicGeometry.Scheme.exists_smaller_affine_open_contained_in_open (X := X') (x := index_map_2)
      (U := U ⊓ ⟨O, is_open_union⟩) ⟨h_mem_closed_ball, all_in_o⟩
  have hVU : (V : X'.Opens) ≤ U := le_trans h_approx_bound_11 inf_le_left
  have h_proper_analytic : ideal_sheaf_data_restrict (sup_ideal_from_list (extend_ideal_sheaf_list π Z T.boundary)
        (J.image (extend_ideal_sheaf_list_index_cast π Z T.boundary))) (V : X'.Opens)
      = (c.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal (J.image h_witness_4) :=
    section_restriction_compat hVU c _ _ hZU
  have h_proper_analytic_6 : ideal_sheaf_data_restrict (ideal_sheaf_data_comap π Z) (V : X'.Opens)
      = (c.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal {t₀} :=
    section_restriction_compat hVU c _ _ log_defect_sum_eq
  refine support_not_inclusion_from_disjoint_index (π ≫ T.stratum_inclusion) V.2
    (c.restrict_embedding_to_smaller_subalgebra hVU) _ _ (J.image h_witness_4) t₀ t0_not_in_image h_proper_analytic h_proper_analytic_6 index_map_2 h_intro_var_31 h_mem_sup_ideal ?_
  rintro x ⟨hxA, hxV⟩
  have vec_in_lifted_ideal := h_approx_bound_11 hxV
  have h_x_ne_zero : x ∈ O := vec_in_lifted_ideal.2
  have hCE : C' ⊆ (↑(ideal_sheaf_data_comap π Z).support : Set ↥X') :=
    (neg_varpi_le_xi.mem_closed_set_iff
      (Scheme.IdealSheafData.support (ideal_sheaf_data_comap π Z)).isClosed).mp hmem
  exact hCE (h_dim_result ⟨h_x_ne_zero, hxA⟩)

theorem main_inductive_step_ideal_sheaf_smooth_resolution_3 :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (J₀ : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ maximal_irreducible_components T.boundary J₀,
          ∀ (base_result_concludes_main_package : IsOpen (⇑(sup_ideal_from_list T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞)) (X' : Scheme.{u})
            (π : X' ⟶ T.scheme),
            normalized_blowup π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) →
              ∀ (J : Finset (Fin T.boundary.length)),
                ∀ C' ∈ maximal_irreducible_components
                      (extend_ideal_sheaf_list π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) T.boundary)
                      (Finset.image
                        (extend_ideal_sheaf_list_index_cast π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) T.boundary) J),
                  ∀ index_map_2 : ↥X', IsGenericPoint index_map_2 C' →
                    index_map_2 ∉ (ideal_sheaf_data_comap π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package)).support ∧
                      ∃ C ∈ maximal_irreducible_components T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              (↑(ideal_sheaf_data_comap π
                                  (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package)).support : Set ↥X')) ∧
                            ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π index_map_2 = ξ := by
  intro T hT J₀ 𝒞 h𝒞 base_result_concludes_main_package X' π hπ J C' hC' index_map_2 neg_varpi_le_xi
  have : IsNoetherian T.scheme := hT.noetherian_scheme_from_condition
  have : IsNoetherian X' := noetherian_of_ideal_condition hπ
  have : IsLocallyNoetherian X' := inferInstance
  have : NoetherianSpace ↥X' := inferInstance
  obtain ⟨hc_prime_left, w_cover_component, h_third_component_3⟩ := hC'
  have ideal_containment_result : locally_generated_by_chart T.stratum_inclusion (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) T.boundary :=
    boundary_chart_stratification.boundary_chart_satisfies_condition T hT J₀ 𝒞 h𝒞 base_result_concludes_main_package
  have h_not_in_support_2 : index_map_2 ∉ (ideal_sheaf_data_comap π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package)).support :=
    generic_point_not_in_special_support T _ ideal_containment_result X' π hπ J C' hc_prime_left w_cover_component h_third_component_3 index_map_2 neg_varpi_le_xi
  have h_not_in_support_5 : π index_map_2 ∉ (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package).support := by
    intro hcon
    apply h_not_in_support_2
    have h0 : index_map_2 ∈ (↑((ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package).comap π).support : Set ↥X') := by
      rw [comap_support_equals_preimage]
      exact hcon
    exact h0
  have h_mem_sup_ideal : index_map_2 ∈ (sup_ideal_from_list
      (extend_ideal_sheaf_list π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) T.boundary)
      (J.image (extend_ideal_sheaf_list_index_cast π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) T.boundary))).support :=
    w_cover_component neg_varpi_le_xi.mem
  have h_in_or_inv : π index_map_2 ∈ (sup_ideal_from_list T.boundary J).support :=
    (support_mapped_list_eq_image_support π _ T.boundary J index_map_2 h_not_in_support_5).mp h_mem_sup_ideal
  have h_is_closed_support_2 : IsClosed ((sup_ideal_from_list T.boundary J).support : Set ↥T.scheme) :=
    (Scheme.IdealSheafData.support (sup_ideal_from_list T.boundary J)).isClosed
  have h_closure_2 : closure ({π index_map_2} : Set ↥T.scheme)
      ⊆ ((sup_ideal_from_list T.boundary J).support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr h_in_or_inv) h_is_closed_support_2
  have hmax : ∀ D : Set ↥T.scheme, IsIrreducible D → closure ({π index_map_2} : Set ↥T.scheme) ⊆ D →
      D ⊆ ((sup_ideal_from_list T.boundary J).support : Set ↥T.scheme) →
      D = closure ({π index_map_2} : Set ↥T.scheme) := by
    intro D h_irred_component hCD hDA
    obtain ⟨η, h_eta_prop_2⟩ : ∃ η : ↥T.scheme, IsGenericPoint η (closure D) :=
      QuasiSober.sober (IsIrreducible.closure h_irred_component) isClosed_closure
    have h_mem_closure : π index_map_2 ∈ closure D :=
      subset_closure (hCD (subset_closure (Set.mem_singleton _)))
    have eta_not_in_support_2 : η ∉ (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package).support := by
      intro hcon
      apply h_not_in_support_5
      have h1 : closure D
          ⊆ (↑(ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package).support : Set ↥T.scheme) := by
        rw [← h_eta_prop_2]
        exact closure_minimal (Set.singleton_subset_iff.mpr hcon)
          (Scheme.IdealSheafData.support (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package)).isClosed
      exact h1 h_mem_closure
    have hs : π index_map_2 ∈ closure ({η} : Set ↥T.scheme) := by
      rw [h_eta_prop_2]; exact h_mem_closure
    obtain ⟨x, h_point_lift, term_qmfbui⟩ := scheme_closure_point_lift π
      (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) hπ η eta_not_in_support_2 index_map_2 h_not_in_support_5 hs
    have h_pi_not_support : π x ∉ (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package).support := by
      rw [h_point_lift]; exact eta_not_in_support_2
    have mem_sup_ideal : x ∈ (sup_ideal_from_list
        (extend_ideal_sheaf_list π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) T.boundary)
        (J.image (extend_ideal_sheaf_list_index_cast π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) T.boundary))).support := by
      refine (support_mapped_list_eq_image_support π _ T.boundary J x h_pi_not_support).mpr ?_
      have h1 : π x ∈ closure D := by
        rw [h_point_lift]; exact h_eta_prop_2.mem
      exact (closure_minimal hDA h_is_closed_support_2) h1
    have h_closure_subset_3 : closure ({x} : Set ↥X') ⊆ (↑(sup_ideal_from_list
        (extend_ideal_sheaf_list π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) T.boundary)
        (J.image (extend_ideal_sheaf_list_index_cast π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) T.boundary))).support
          : Set ↥X') :=
      closure_minimal (Set.singleton_subset_iff.mpr mem_sup_ideal)
        (Scheme.IdealSheafData.support (sup_ideal_from_list
          (extend_ideal_sheaf_list π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) T.boundary)
          (J.image (extend_ideal_sheaf_list_index_cast π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) T.boundary)))).isClosed
    have c_subset_closure : C' ⊆ closure ({x} : Set ↥X') :=
      (neg_varpi_le_xi.mem_closed_set_iff isClosed_closure).mp term_qmfbui
    have h_closure_subset : closure ({x} : Set ↥X') = C' :=
      h_third_component_3 _ (IsIrreducible.closure isIrreducible_singleton) c_subset_closure h_closure_subset_3
    have h_c_prime : x ∈ C' := by
      rw [← h_closure_subset]; exact subset_closure (Set.mem_singleton x)
    have hx_closure : x ∈ closure ({index_map_2} : Set ↥X') := by
      rw [neg_varpi_le_xi.def]
      exact h_c_prime
    have pi_mem_closure : π x ∈ closure ({π index_map_2} : Set ↥T.scheme) := by
      have hsub : closure ({index_map_2} : Set ↥X')
          ⊆ ⇑π.base ⁻¹' closure ({π index_map_2} : Set ↥T.scheme) := by
        refine closure_minimal (Set.singleton_subset_iff.mpr ?_) ?_
        · exact subset_closure (Set.mem_singleton _)
        · exact isClosed_closure.preimage π.base.hom.continuous
      exact hsub hx_closure
    refine Set.Subset.antisymm ?_ hCD
    have h2 : closure D ⊆ closure ({π index_map_2} : Set ↥T.scheme) := by
      rw [← h_eta_prop_2]
      refine closure_minimal (Set.singleton_subset_iff.mpr ?_) isClosed_closure
      rw [← h_point_lift]; exact pi_mem_closure
    exact fun z hz => h2 (subset_closure hz)
  have h_max_irred : closure ({π index_map_2} : Set ↥T.scheme) ∈ maximal_irreducible_components T.boundary J :=
    ⟨IsIrreducible.closure isIrreducible_singleton, h_closure_2, hmax⟩
  have h_bound_34 : closure ({π index_map_2} : Set ↥T.scheme) ∉ 𝒞 := by
    intro hcon
    apply h_not_in_support_5
    have h1 : π index_map_2 ∈ ⋃₀ 𝒞 := ⟨_, hcon, subset_closure (Set.mem_singleton _)⟩
    rw [← boundary_section_support_eq_union T hT J₀ 𝒞 h𝒞 base_result_concludes_main_package] at h1
    exact h1
  have h_complexity_eq : C' = closure ((⇑π ⁻¹' closure ({π index_map_2} : Set ↥T.scheme)) \
      (↑(ideal_sheaf_data_comap π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package)).support : Set ↥X')) := by
    apply Set.Subset.antisymm
    · rw [← neg_varpi_le_xi.def]
      refine closure_mono (Set.singleton_subset_iff.mpr ?_)
      exact ⟨subset_closure (Set.mem_singleton _), h_not_in_support_2⟩
    · refine closure_minimal ?_ ?_
      · rintro x ⟨hx1, hx2⟩
        have h_pi_not_support : π x ∉ (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package).support := by
          intro hcon
          apply hx2
          have h0 : x ∈ (↑((ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package).comap π).support
              : Set ↥X') := by
            rw [comap_support_equals_preimage]
            exact hcon
          exact h0
        obtain ⟨x₀, hx₀, hxx₀⟩ := scheme_closure_point_lift π
          (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) hπ (π index_map_2) h_not_in_support_5 x h_pi_not_support hx1
        have x_eq_w : x₀ = index_map_2 :=
          scheme_morphism_injective_away_from_support π (ideal_sheaf_data_from_cover T.boundary J₀ 𝒞 base_result_concludes_main_package) hπ x₀ index_map_2
            (by rw [hx₀]; exact h_not_in_support_5) h_not_in_support_5 hx₀
        rw [x_eq_w] at hxx₀
        rw [← neg_varpi_le_xi.def]
        exact hxx₀
      · rw [← neg_varpi_le_xi.def]
        exact isClosed_closure
  refine ⟨h_not_in_support_2, closure ({π index_map_2} : Set ↥T.scheme), h_max_irred, h_bound_34, h_complexity_eq, ?_⟩
  intro ξ hgen
  have h0 : IsGenericPoint (π index_map_2) (closure ({π index_map_2} : Set ↥T.scheme)) := rfl
  exact IsGenericPoint.eq h0 hgen

end ideal_sheaf_smooth_resolution

end
