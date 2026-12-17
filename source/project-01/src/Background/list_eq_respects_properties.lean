import Mathlib
import Background.stalk_ideal_germ
import Background.pullback_naturality
import Background.closed_immersion_pullback
import Background.flat_boundary_compatibility
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_comap
import Background.diagram_morphism_tower
import Background.tow_structure_preserved
import Background.ideal_sheaf_local_span
import Background.ideal_sheaf_pullback_tower
import Background.smooth_chain_reindex
import Background.ideal_sheaf_pullback_iso
import Background.divisor_cover_construction
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.ideal_sheaf_pullback_3
import Background.resolution_singularity_inductive
import Background.ideal_sheaf_list_relation
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.scheme_dim_invariant
import Background.normalized_blowup_sequence

universe u v

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace stratification_lift_equality

private theorem list_replace_element {α : Type v} (L : List α) (i : ℕ)
    (h : i < L.length) : L.take i ++ L[i] :: L.drop (i + 1) = L := by
  rw [List.cons_getElem_drop_succ, List.take_append_drop]

private theorem beq_respects_list_eq_right {X : Scheme.{u}} (L₁ L₂ L₂' : List X.IdealSheafData)
    (h : L₂ = L₂') (hbe : torsion_data.equivalent_non_top L₁ L₂') :
    torsion_data.equivalent_non_top L₁ L₂ := by
  subst h
  exact hbe

private theorem beq_respects_list_eq_both {X : Scheme.{u}} (L₁ L₁' L₂ L₂' : List X.IdealSheafData)
    (h₁ : L₁ = L₁') (h₂ : L₂ = L₂') (hbe : torsion_data.equivalent_non_top L₁' L₂') :
    torsion_data.equivalent_non_top L₁ L₂ := by
  subst h₁
  subst h₂
  exact hbe

private theorem property_respects_eq_stratification_lift_equality_2 {X₀ Y₀ : Scheme.{u}} (φ : Y₀ ⟶ X₀) (h_blowup_seq : blowup_sequence X₀)
    {t₁ t₂ : blowup_sequence Y₀} (h : t₁ = t₂) (hp : stratification_lift φ t₁ h_blowup_seq) :
    stratification_lift φ t₂ h_blowup_seq := by
  subst h
  exact hp

private theorem transport_heq_property (F : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) {X₀ : Scheme.{u}}
    (h_blowup_seq : blowup_sequence X₀) {T₁ T₂ : torsion_data.{u}} (h : T₁ = T₂)
    (φ₁ : T₁.scheme ⟶ X₀) (φ₂ : T₂.scheme ⟶ X₀) (hφ : HEq φ₁ φ₂)
    (hp : stratification_lift φ₁ (F T₁).toblowup_sequence h_blowup_seq) :
    stratification_lift φ₂ (F T₂).toblowup_sequence h_blowup_seq := by
  subst h
  have hee : φ₁ = φ₂ := eq_of_heq hφ
  subst hee
  exact hp

private theorem field_respects_eq {T₁ T₂ : torsion_data.{u}} (h : T₁ = T₂) (ratio_le_sum_cross : T₂.good_hypotheses) :
    T₁.good_hypotheses := by
  subst h
  exact ratio_le_sum_cross

private theorem dim_property_respects_eq {T₁ T₂ : torsion_data.{u}} (h : T₁ = T₂) (P : ℕ → Prop)
    (hp : P T₂.dim) : P T₁.dim := by
  subst h
  exact hp

private theorem property_respects_eq_stratification_lift_equality_3 {T₁ T₂ : torsion_data.{u}} (h : T₁ = T₂)
    (ho : T₂.multiplicity_bound_torsion_data_pullback_tower) : T₁.multiplicity_bound_torsion_data_pullback_tower := by
  subst h
  exact ho

private theorem locally_of_finite_type_respects_equality {T₁ T₂ : torsion_data.{u}} (h : T₁ = T₂)
    (h₂ : AlgebraicGeometry.LocallyOfFiniteType T₂.stratum_inclusion) :
    AlgebraicGeometry.LocallyOfFiniteType T₁.stratum_inclusion := by
  subst h
  exact h₂

private theorem eq_transport_stratification_lift_equality {T₁ T₂ : torsion_data.{u}} (h : T₁ = T₂)
    (h₁ : AlgebraicGeometry.LocallyOfFiniteType T₁.stratum_inclusion)
    (h₂ : AlgebraicGeometry.LocallyOfFiniteType T₂.stratum_inclusion)
    (hd : T₂.finite_type_multiplicity_condition h₂) : T₁.finite_type_multiplicity_condition h₁ := by
  subst h
  exact hd

private theorem shifted_family_preservation
    (P : ℕ → Prop) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j c : ℕ)
    (hshift : concatenation_compatibility P A)
    (W : torsion_data.{u}) (h_intro_param_2 : P W.dim) (alg_map_in_oval : W.multiplicity_bound_torsion_data_pullback_tower)
    (locally_finite_type_10 : AlgebraicGeometry.LocallyOfFiniteType W.stratum_inclusion) (h_intro_49 : W.finite_type_multiplicity_condition locally_finite_type_10)
    (E₁ E₂ E₁' E₂' : List W.scheme.IdealSheafData) (derivation_structure_standard_etale_charts : W.scheme.IdealSheafData)
    (equiv_non_top_3 : torsion_data.equivalent_non_top E₁ E₁')
    (equiv_non_top_2 : torsion_data.equivalent_non_top E₂ E₂')
    (hlen : E₁.length = j) (hlen' : E₁'.length = c)
    (hV1 : (W.set_boundary (E₁ ++ derivation_structure_standard_etale_charts :: E₂)).good_hypotheses)
    (hV2 : (W.set_boundary (E₁' ++ derivation_structure_standard_etale_charts :: E₂')).good_hypotheses)
    {X₀ : Scheme.{u}} (φ : (W.set_boundary (E₁ ++ derivation_structure_standard_etale_charts :: E₂)).scheme ⟶ X₀)
    (h_blowup_seq : blowup_sequence X₀)
    (pullback_pos_def_instance : stratification_lift φ (A j (W.set_boundary (E₁ ++ derivation_structure_standard_etale_charts :: E₂))).toblowup_sequence h_blowup_seq) :
    stratification_lift φ (A c (W.set_boundary (E₁' ++ derivation_structure_standard_etale_charts :: E₂'))).toblowup_sequence h_blowup_seq := by
  have q_exists := hshift.shift W h_intro_param_2 alg_map_in_oval locally_finite_type_10 h_intro_49 E₁ E₂ E₁' E₂' derivation_structure_standard_etale_charts equiv_non_top_3 equiv_non_top_2 hV1 hV2
  rw [hlen, hlen'] at q_exists
  exact stratification_lift.lift_equiv_trans pullback_pos_def_instance q_exists

private theorem smooth_pullback_family_transfer
    (P : ℕ → Prop) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (closed_ball_in_X : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j c : ℕ)
    (hspec : boundary_step_inductive_hypothesis P j (A j) closed_ball_in_X) (hshift : concatenation_compatibility P A)
    (V : torsion_data.{u}) (h_good_hypotheses_3 : V.good_hypotheses) (hP : P V.dim) (hO : V.multiplicity_bound_torsion_data_pullback_tower)
    (h_locally_finite_type_17 : AlgebraicGeometry.LocallyOfFiniteType V.stratum_inclusion) (h_param_power_bound : V.finite_type_multiplicity_condition h_locally_finite_type_17)
    (Y : Scheme.{u}) (h_eq_3 : Y ⟶ Spec (CommRingCat.of V.base)) (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : Y ⟶ V.scheme)
    (eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth map_commutes_homogeneous_component_linear_forms_and_integrality_conditions) (hq_mem : map_commutes_homogeneous_component_linear_forms_and_integrality_conditions ≫ V.stratum_inclusion = h_eq_3)
    (LT : List Y.IdealSheafData)
    (good_hypotheses_5 : ((V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).set_boundary LT).good_hypotheses)
    (hP' : P ((V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).set_boundary LT).dim)
    (h_comap_bound : ((V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).set_boundary LT).multiplicity_bound_torsion_data_pullback_tower)
    (h_locally_finite_type_13 : AlgebraicGeometry.LocallyOfFiniteType
      ((V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).set_boundary LT).stratum_inclusion)
    (sheaf_restrict_eq_2 : ((V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).set_boundary LT).finite_type_multiplicity_condition h_locally_finite_type_13)
    (theta_abelian_variety_heights : List V.scheme.IdealSheafData) (h_lv_zero : V.boundary = theta_abelian_variety_heights)
    (h_index_lt : j < theta_abelian_variety_heights.length) (c_lt_length : c < LT.length)
    (exists_index_x : (theta_abelian_variety_heights[j]'h_index_lt).comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions = LT[c]'c_lt_length)
    (term_wrzedy : torsion_data.equivalent_non_top (theta_abelian_variety_heights.map (fun D => D.comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions)) LT)
    (hpre : torsion_data.equivalent_non_top ((theta_abelian_variety_heights.take j).map (fun D => D.comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions)) (LT.take c))
    (s_prime_u_ne_zero : torsion_data.equivalent_non_top ((theta_abelian_variety_heights.drop (j + 1)).map (fun D => D.comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions))
      (LT.drop (c + 1))) :
    stratification_lift map_commutes_homogeneous_component_linear_forms_and_integrality_conditions (A c ((V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).set_boundary LT)).toblowup_sequence
      (A j V).toblowup_sequence := by
  have := eval_homogeneous_scaling_integral_nullstellensatz
  have pullback_boundary_eq : (V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).boundary = theta_abelian_variety_heights.map (fun D => D.comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions) :=
    (torsion_data.pullback_boundary V Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).trans
      (congrArg (List.map (fun D => D.comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions)) h_lv_zero)
  have h_existence_4 : j < V.boundary.length := by
    rw [h_lv_zero]
    exact h_index_lt
  have j_lt_iterated : (theta_abelian_variety_heights.map (fun D => D.comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions)).length = theta_abelian_variety_heights.length := by simp
  have boundary_length_eq : (V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).boundary.length = theta_abelian_variety_heights.length := by
    rw [pullback_boundary_eq]
    exact j_lt_iterated
  have h_index_lt_length : j < (V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).boundary.length := by
    rw [boundary_length_eq]
    exact h_index_lt
  have h_meromorphic_entries : P (V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).dim := hP'
  have h_intro_var_21 : (V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).multiplicity_bound_torsion_data_pullback_tower := h_comap_bound
  have locally_finite_type_10 : AlgebraicGeometry.LocallyOfFiniteType (V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).stratum_inclusion := h_locally_finite_type_13
  have h_bound_14 : (V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).finite_type_multiplicity_condition locally_finite_type_10 := sheaf_restrict_eq_2
  have h_equiv_non_top : torsion_data.equivalent_non_top LT (V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).boundary :=
    beq_respects_list_eq_right LT (V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).boundary
      (theta_abelian_variety_heights.map (fun D => D.comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions)) pullback_boundary_eq term_wrzedy.symm
  have h_good_hypotheses_15 : (V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).good_hypotheses :=
    torsion_data.trivial_instance_boundary_preservation ((V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).set_boundary LT)
      (V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).boundary good_hypotheses_5 h_equiv_non_top
  have divisor_list_append : (theta_abelian_variety_heights.take j).map (fun D => D.comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions) ++ (LT[c]'c_lt_length)
        :: (theta_abelian_variety_heights.drop (j + 1)).map (fun D => D.comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions) = theta_abelian_variety_heights.map (fun D => D.comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions) := by
    rw [← exists_index_x]
    have h := congrArg (fun L : List V.scheme.IdealSheafData => L.map (fun D => D.comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions))
      (list_replace_element theta_abelian_variety_heights j h_index_lt)
    simpa only [List.map_append, List.map_cons] using h
  have h_lt_decompose : LT.take c ++ (LT[c]'c_lt_length) :: LT.drop (c + 1) = LT :=
    list_replace_element LT c c_lt_length
  have h_set_boundary_2 : (V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).set_boundary
        ((theta_abelian_variety_heights.take j).map (fun D => D.comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions) ++ (LT[c]'c_lt_length)
          :: (theta_abelian_variety_heights.drop (j + 1)).map (fun D => D.comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions)) = V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions :=
    (congrArg (torsion_data.set_boundary (V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions))
      (divisor_list_append.trans pullback_boundary_eq.symm)).trans (torsion_data.extend_roundtrip_id _)
  have h_set_boundary_4 : (V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).set_boundary
        (LT.take c ++ (LT[c]'c_lt_length) :: LT.drop (c + 1))
      = (V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).set_boundary LT :=
    congrArg (torsion_data.set_boundary (V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions)) h_lt_decompose
  have h_boundary_step_result := hspec.boundary_step_smooth_base_change V h_good_hypotheses_3 hP hO h_param_power_bound h_existence_4 Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions hq_mem h_good_hypotheses_15 h_meromorphic_entries h_intro_var_21 h_bound_14 h_index_lt_length
  have h_weight_bound_11 : stratification_lift map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
      (A j ((V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).set_boundary
        ((theta_abelian_variety_heights.take j).map (fun D => D.comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions) ++ (LT[c]'c_lt_length)
          :: (theta_abelian_variety_heights.drop (j + 1)).map (fun D => D.comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions)))).toblowup_sequence
      (A j V).toblowup_sequence :=
    property_respects_eq_stratification_lift_equality_2 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions (A j V).toblowup_sequence
      (eq_of_heq ((A j).uniform_family_heq h_set_boundary_2.symm)) h_boundary_step_result
  have hV1 : ((V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).set_boundary
      ((theta_abelian_variety_heights.take j).map (fun D => D.comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions) ++ (LT[c]'c_lt_length)
        :: (theta_abelian_variety_heights.drop (j + 1)).map (fun D => D.comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions))).good_hypotheses := by
    rw [h_set_boundary_2]
    exact h_good_hypotheses_15
  have hV2 : ((V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions).set_boundary
      (LT.take c ++ (LT[c]'c_lt_length) :: LT.drop (c + 1))).good_hypotheses := by
    rw [h_set_boundary_4]
    exact good_hypotheses_5
  have comap_length_eq_j : ((theta_abelian_variety_heights.take j).map (fun D => D.comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions)).length = j := by
    simp only [List.length_map, List.length_take]
    omega
  have take_length_eq_2 : (LT.take c).length = c := by
    simp only [List.length_take]
    omega
  have hres := shifted_family_preservation P A j c hshift (V.pullback_structure Y h_eq_3 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions) h_meromorphic_entries h_intro_var_21 locally_finite_type_10 h_bound_14
    ((theta_abelian_variety_heights.take j).map (fun D => D.comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions)) ((theta_abelian_variety_heights.drop (j + 1)).map (fun D => D.comap map_commutes_homogeneous_component_linear_forms_and_integrality_conditions))
    (LT.take c) (LT.drop (c + 1)) (LT[c]'c_lt_length) hpre s_prime_u_ne_zero comap_length_eq_j take_length_eq_2 hV1 hV2 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
    (A j V).toblowup_sequence h_weight_bound_11
  exact property_respects_eq_stratification_lift_equality_2 map_commutes_homogeneous_component_linear_forms_and_integrality_conditions (A j V).toblowup_sequence
    (eq_of_heq ((A c).uniform_family_heq h_set_boundary_4)) hres

variable (P : ℕ → Prop) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (closed_ball_in_X : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ)
  (S : torsion_data.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
  (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
  (s' : deformation_data_ideal_sheaf_smooth_resolution (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).ideal
      (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).mult (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary)
  (flatness_data : covering_data_ideal_sheaf_smooth_resolution q s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
  (locally_finite_type_9 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
  (h_locally_finite_type_8 : AlgebraicGeometry.LocallyOfFiniteType
    (s'.proj s'.length ≫ (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion))

theorem blowup_family_compatibility
    (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (hspec : boundary_step_inductive_hypothesis P j (A j) closed_ball_in_X)
    (hshift : concatenation_compatibility P A)
    (hV : S.good_hypotheses) (hV' : (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).good_hypotheses)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_comap_bound : ∀ x : ↥(stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).scheme,
      ideal_sheaf_order (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (w_mem : (S.boundary[j]'hj).comap q ≠ ⊤)
    (h_product_bound_3 : P (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [] 0).dim)
    (hVU : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [] 0).good_hypotheses)
    (h_extend_scheme_4 : P (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8 [] 0).dim)
    (hVU' : (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8 [] 0).good_hypotheses) :
    stratification_lift flatness_data.top_stratum_inclusion
      (A (stratified_ideal_sheaf_list.boundary_pullback_count S q j)
        (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8 [] 0)).toblowup_sequence
      (A j (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [] 0)).toblowup_sequence := by
  classical
  have flat_instance_6 : AlgebraicGeometry.Flat q := inferInstance
  have h_smooth_inclusion : AlgebraicGeometry.Smooth flatness_data.top_stratum_inclusion := flatness_data.smooth_terminal_map
  have eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.stratum_inclusion) := by
    have h_smooth_5 := hVU.smooth
    rwa [stratification_lift_construction.thickening_data_base_scheme] at h_smooth_5
  have pb_ne_zero := stratified_ideal_sheaf_list.comap_decomposition_stratified_ideal_sheaf_list S q s s' flatness_data h_nonzero_points_sum hV hV' locally_finite_type_9 h_locally_finite_type_8 eval_homogeneous_scaling_integral_nullstellensatz [] 0 0
  have h_preimage_compl := stratification_lift_construction.blowup_result_has_property h_nonzero_points_sum S hV hm hO s locally_finite_type_9 [] 0 hVU
  have h_mul_le_11 := stratification_lift_construction.blowup_result_satisfies_condition h_nonzero_points_sum S hV hm hO s locally_finite_type_9 [] 0 hVU
  have h_blowup_property := stratification_lift_construction.blowup_result_has_property h_nonzero_points_sum (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) hV' hm h_comap_bound s'
    h_locally_finite_type_8 [] 0 hVU'
  have h_blowup_result := stratification_lift_construction.blowup_result_satisfies_condition h_nonzero_points_sum (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) hV' hm h_comap_bound s'
    h_locally_finite_type_8 [] 0 hVU'
  have b_in_k0 : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [] 0).boundary = s.boundary s.length := by
    simp
  have h_s_lt_j_plus_l : j < (s.boundary s.length).length :=
    lt_of_lt_of_le hj (stratified_ideal_sheaf_list.ideal_sheaf_traversal_boundary_length_bound S s)
  have c_lt_length : stratified_ideal_sheaf_list.boundary_pullback_count S q j < (s'.boundary s'.length).length :=
    lt_of_lt_of_le (stratified_ideal_sheaf_list.boundary_pullback_count_lt_full S q j hj w_mem)
      (stratified_ideal_sheaf_list.ideal_sheaf_traversal_boundary_length_bound (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s')
  have exists_index_x : ((s.boundary s.length)[j]'h_s_lt_j_plus_l).comap flatness_data.top_stratum_inclusion
      = (s'.boundary s'.length)[stratified_ideal_sheaf_list.boundary_pullback_count S q j]'c_lt_length :=
    stratified_ideal_sheaf_list.boundary_comap_index_shift S q s s' flatness_data h_nonzero_points_sum hV hV' j hj w_mem
  have term_wrzedy : torsion_data.equivalent_non_top
      ((s.boundary s.length).map (fun D => D.comap flatness_data.top_stratum_inclusion)) (s'.boundary s'.length) :=
    ((stratified_ideal_sheaf_list.ideal_boundary_comap_decomposition S q s s' flatness_data h_nonzero_points_sum hV hV').2).symm
  have hpre : torsion_data.equivalent_non_top
      (((s.boundary s.length).take j).map (fun D => D.comap flatness_data.top_stratum_inclusion))
      ((s'.boundary s'.length).take (stratified_ideal_sheaf_list.boundary_pullback_count S q j)) :=
    stratified_ideal_sheaf_list.boundary_take_relation S q s s' flatness_data h_nonzero_points_sum hV hV' j (le_of_lt hj)
  have h_adic_bound : torsion_data.equivalent_non_top
      (((s.boundary s.length).take (j + 1)).map (fun D => D.comap flatness_data.top_stratum_inclusion))
      ((s'.boundary s'.length).take (stratified_ideal_sheaf_list.boundary_pullback_count S q j + 1)) := by
    have hh := stratified_ideal_sheaf_list.boundary_take_relation S q s s' flatness_data h_nonzero_points_sum hV hV' (j + 1) hj
    rwa [stratified_ideal_sheaf_list.boundary_pullback_count_nontrivial_comap S q j hj w_mem] at hh
  have comap_boundary_take : ((s.boundary s.length).take (j + 1)).map (fun D => D.comap flatness_data.top_stratum_inclusion)
        ++ ((s.boundary s.length).drop (j + 1)).map (fun D => D.comap flatness_data.top_stratum_inclusion)
      = (s.boundary s.length).map (fun D => D.comap flatness_data.top_stratum_inclusion) := by
    rw [← List.map_append, List.take_append_drop]
  have h_boundary_take : (s'.boundary s'.length).take (stratified_ideal_sheaf_list.boundary_pullback_count S q j + 1)
        ++ (s'.boundary s'.length).drop (stratified_ideal_sheaf_list.boundary_pullback_count S q j + 1)
      = s'.boundary s'.length := List.take_append_drop _ _
  have happ := beq_respects_list_eq_both _ _ _ _ comap_boundary_take h_boundary_take term_wrzedy
  have s_prime_u_ne_zero := stratified_ideal_sheaf_list.ideal_sheaf_list_relation_append_cancel happ h_adic_bound
  have field_eq_result := field_respects_eq pb_ne_zero hVU'
  have h_dim_eq_3 := dim_property_respects_eq pb_ne_zero P h_extend_scheme_4
  have h_intro_6 := property_respects_eq_stratification_lift_equality_3 pb_ne_zero h_blowup_property
  have h_finite_type_eq := locally_of_finite_type_respects_equality pb_ne_zero hVU'.locally_finite_type_13
  have lift_eq_holds := eq_transport_stratification_lift_equality pb_ne_zero h_finite_type_eq hVU'.locally_finite_type_13 h_blowup_result
  have hinner := smooth_pullback_family_transfer P A closed_ball_in_X j (stratified_ideal_sheaf_list.boundary_pullback_count S q j) hspec hshift
    (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [] 0) hVU h_product_bound_3 h_preimage_compl hVU.locally_finite_type_13 h_mul_le_11
    (s'.obj s'.length) (flatness_data.top_stratum_inclusion ≫ (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [] 0).stratum_inclusion)
    flatness_data.top_stratum_inclusion h_smooth_inclusion rfl (s'.boundary s'.length)
    field_eq_result h_dim_eq_3 h_intro_6 h_finite_type_eq lift_eq_holds
    (s.boundary s.length) b_in_k0 h_s_lt_j_plus_l c_lt_length exists_index_x term_wrzedy hpre s_prime_u_ne_zero
  exact transport_heq_property (A (stratified_ideal_sheaf_list.boundary_pullback_count S q j))
    (A j (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [] 0)).toblowup_sequence pb_ne_zero flatness_data.top_stratum_inclusion flatness_data.top_stratum_inclusion
    HEq.rfl hinner

include flatness_data in
theorem blowup_family_via_inductive_scheme
    (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (hspec : boundary_step_inductive_hypothesis P j (A j) closed_ball_in_X)
    (h_substitution_equiv : boundary_step_inductive_hypothesis P (stratified_ideal_sheaf_list.boundary_pullback_count S q j)
      (A (stratified_ideal_sheaf_list.boundary_pullback_count S q j)) closed_ball_in_X)
    (hshift : concatenation_compatibility P A)
    (hV : S.good_hypotheses) (hV' : (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).good_hypotheses)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_comap_bound : ∀ x : ↥(stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).scheme,
      ideal_sheaf_order (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (w_mem : (S.boundary[j]'hj).comap q ≠ ⊤)
    (h_product_bound_3 : P (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [] 0).dim)
    (hVU : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [] 0).good_hypotheses)
    (h_extend_scheme_4 : P (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8 [] 0).dim)
    (hVU' : (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8 [] 0).good_hypotheses)
    (extend_scheme_def_eq : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [] 0).dim ≤ T.dim)
    (extend_scheme : (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8 [] 0).dim ≤ T.dim) :
    stratification_lift q
      (divisor_cover_construction.conditional_resolution_step hinv T (fun S₀ _ i => A i S₀) (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s'
        [] 0 (stratified_ideal_sheaf_list.boundary_pullback_count S q j)).to_ideal_sheaf_data.toblowup_sequence
      (divisor_cover_construction.conditional_resolution_step hinv T (fun S₀ _ i => A i S₀) S s [] 0
        j).to_ideal_sheaf_data.toblowup_sequence := by
  classical
  have h_j_eq_comp : j < ((([] : List (s.obj s.length).IdealSheafData))
      ++ List.drop 0 (s.boundary s.length)).length := by
    simpa using lt_of_lt_of_le hj (stratified_ideal_sheaf_list.ideal_sheaf_traversal_boundary_length_bound S s)
  have h_boundary_count_lt : stratified_ideal_sheaf_list.boundary_pullback_count S q j <
      ((([] : List (s'.obj s'.length).IdealSheafData))
        ++ List.drop 0 (s'.boundary s'.length)).length := by
    simpa using lt_of_lt_of_le (stratified_ideal_sheaf_list.boundary_pullback_count_lt_full S q j hj w_mem)
      (stratified_ideal_sheaf_list.ideal_sheaf_traversal_boundary_length_bound (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s')
  obtain ⟨main_conjunction_third_group_holds, q_exists, -⟩ := stratification_lift_construction.recursive_step_with_extension h_nonzero_points_sum hinv T P A closed_ball_in_X j hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) S hV hm hO s [] 0 locally_finite_type_9 extend_scheme_def_eq h_product_bound_3 hVU h_j_eq_comp (by simp)
  obtain ⟨h_step_result, h_poly_identity_2, -⟩ := stratification_lift_construction.recursive_step_with_extension h_nonzero_points_sum hinv T P A closed_ball_in_X
    (stratified_ideal_sheaf_list.boundary_pullback_count S q j) h_substitution_equiv (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl)
    (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) hV' hm h_comap_bound s' [] 0 h_locally_finite_type_8 extend_scheme h_extend_scheme_4 hVU' h_boundary_count_lt (by simp)
  rw [q_exists, h_poly_identity_2]
  refine lift_preserves_relation_same_field q s _ s' _ hinv flatness_data ?_
  exact covering_data_ideal_sheaf_smooth_resolution.tomatrix_step_function_data_structure
    (stratification_lift.lift_implies_morphism_exists
      (blowup_family_compatibility (P := P) (A := A) (closed_ball_in_X := closed_ball_in_X) (j := j) (S := S) (q := q)
        (s := s) (s' := s') (flatness_data := flatness_data) (locally_finite_type_9 := locally_finite_type_9) (h_locally_finite_type_8 := h_locally_finite_type_8) (h_nonzero_points_sum := h_nonzero_points_sum)
        (hspec := hspec) (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO)
        (h_comap_bound := h_comap_bound) (hj := hj) (w_mem := w_mem) (h_product_bound_3 := h_product_bound_3) (hVU := hVU) (h_extend_scheme_4 := h_extend_scheme_4)
        (hVU' := hVU'))).some

include flatness_data in
def blowup_family_existence
    (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (hspec : boundary_step_inductive_hypothesis P j (A j) closed_ball_in_X)
    (h_substitution_equiv : boundary_step_inductive_hypothesis P (stratified_ideal_sheaf_list.boundary_pullback_count S q j)
      (A (stratified_ideal_sheaf_list.boundary_pullback_count S q j)) closed_ball_in_X)
    (hshift : concatenation_compatibility P A)
    (hV : S.good_hypotheses) (hV' : (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).good_hypotheses)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (h_comap_bound : ∀ x : ↥(stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).scheme,
      ideal_sheaf_order (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (w_mem : (S.boundary[j]'hj).comap q ≠ ⊤)
    (h_product_bound_3 : P (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [] 0).dim)
    (hVU : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [] 0).good_hypotheses)
    (h_extend_scheme_4 : P (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8 [] 0).dim)
    (hVU' : (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8 [] 0).good_hypotheses)
    (extend_scheme_def_eq : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 [] 0).dim ≤ T.dim)
    (extend_scheme : (atlas_tower_lift_construction.extend_scheme_def (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8 [] 0).dim ≤ T.dim) :
    covering_data_ideal_sheaf_smooth_resolution q
      (divisor_cover_construction.conditional_resolution_step hinv T (fun S₀ _ i => A i S₀) (stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s'
        [] 0 (stratified_ideal_sheaf_list.boundary_pullback_count S q j)).to_ideal_sheaf_data.toblowup_sequence
      (divisor_cover_construction.conditional_resolution_step hinv T (fun S₀ _ i => A i S₀) S s [] 0 j).to_ideal_sheaf_data.toblowup_sequence :=
  (stratification_lift.lift_implies_morphism_exists
    (blowup_family_via_inductive_scheme (P := P) (A := A) (closed_ball_in_X := closed_ball_in_X) (j := j) (S := S) (q := q)
      (s := s) (s' := s') (flatness_data := flatness_data) (locally_finite_type_9 := locally_finite_type_9) (h_locally_finite_type_8 := h_locally_finite_type_8)
      (hinv := hinv) (T := T) (h_nonzero_points_sum := h_nonzero_points_sum) (hspec := hspec) (h_substitution_equiv := h_substitution_equiv)
      (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (h_comap_bound := h_comap_bound)
      (hj := hj) (w_mem := w_mem) (h_product_bound_3 := h_product_bound_3) (hVU := hVU) (h_extend_scheme_4 := h_extend_scheme_4) (hVU' := hVU')
      (extend_scheme_def_eq := extend_scheme_def_eq) (extend_scheme := extend_scheme))).some

end stratification_lift_equality

end ideal_sheaf_smooth_resolution

end
