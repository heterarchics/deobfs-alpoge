import Mathlib
import Background.blowup_factorization
import Background.noetherian_preservation
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_filter_shift
import Background.etale_presheaf_compat
import Background.smooth_ideal_local_support
import Background.ideal_sheaf_jacobian_3
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.ideal_sheaf_jacobian_2
import Background.base_change_torsion
import Background.ideal_sheaf_support_5
import Background.filtration_center_data
import Background.scheme_tower_limits
import Background.smooth_pullback_property
import Background.center_pullback_lift
import Background.ideal_sheaf_pullback
import Background.scheme_open_cover_reduced
import Background.smooth_ideal_transfer
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_power_iteration
import Background.ideal_sheaf_pullback_7
import Background.ideal_sheaf_lcm_bound
import Background.ideal_sheaf_power_bound
import Background.weighted_sum_ideal_sheaf
import Background.ideal_sheaf_smooth_resolution
import Background.closed_immersion_pullback
import Background.comap_ideal_sheaf
import Background.ideal_sheaf_conditions_2
import Background.scheme_krull_dimension
import Background.krull_dim_local_bound
import Background.borel_dimension_induction
import Background.resolution_sheaf_data
import Background.monomial_ideal_ordering
import Background.ideal_sheaf_local_span
import Background.ideal_sheaf_list_equiv
import Background.ideal_sheaf_base_change
import Background.ideal_sheaf_smooth_resolution_2
import Background.ideal_sheaf_pullback_tower
import Background.ideal_sheaf_tower_3
import Background.open_immersion_local_property
import Background.etale_ideal_chain_extension
import Background.smooth_ideal_sheaf_multiplicity
import Background.open_immersion_factorization
import Background.divisor_cover_construction
import Background.filtration_boundary_separation
import Background.ideal_sheaf_vanishing_transfer
import Background.ideal_sheaf_support_3
import Background.resolution_inductive_hypothesis
import Background.tower_state_extension
import Background.approximation_blowup_convergence
import Background.ideal_sheaf_deriv_bound
import Background.thomassen_char_ideal_support
import Background.ideal_sheaf_pullback_2
import Background.specialization_ideal_sheaf
import Background.blowup_stratification_lift
import Background.smooth_tower_fiber
import Background.scheme_cover_open_immersion
import Background.smooth_pullback_ideal_sheaf
import Background.flat_morphism_properties
import Background.smooth_target_ideal_sheaf
import Background.resolution_singularity_inductive
import Background.ideal_sheaf_pullback_4
import Background.ideal_sheaf_resolution_3
import Background.smooth_morphism_compat
import Background.boundary_compatibility_filtration
import Background.ideal_sheaf_list_relation
import Background.filtration_iso_over_equiv
import Background.ideal_sheaf_construction
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.iso_comap_blowup
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.scheme_dim_invariant
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution.smooth_base_change

theorem all_hypotheses_bundle_alias : all_hypotheses_bundle_ideal_sheaf_smooth_resolution.{u} :=
  main_result_3_ideal_sheaf_smooth_resolution_2 ideal_sheaf_data_instance.{u} ideal_sheaf_data_instance2.{u}

theorem tale_localization_existence_alias : tale_localization_existence.{u} := by
  apply ideal_sheaf_smooth_resolution.smooth_etal_cover_agreeing_ideal_sheaf_data

theorem ci_implies : inductive_hypothesis_resolution.smooth_target_property.{u} := by
  rw [inductive_hypothesis_resolution.smooth_base_change_preserves_property]
  intro T hV Y q h aeval_homogeneous_scaling_span_integrality_transcendence hqc hq
  have : AlgebraicGeometry.Smooth h := aeval_homogeneous_scaling_span_integrality_transcendence
  have : AlgebraicGeometry.QuasiCompact q := hqc
  exact torsion_data.smooth_pullback_preserves_property T hV Y q h hq

theorem fiber_index_prop_alias : fiber_pullback_ideal_sheaf.fiber_index_prop.{u} := by
  unfold ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.fiber_index_prop
  intros
  apply torsion_data.good_hypotheses_preserved_under_base_change
  all_goals assumption

theorem ideal_pullback_compat_alias : fiber_pullback_ideal_sheaf.ideal_pullback_compat.{u} := by
  intro T L _ _ f hV y
  have : CharZero T.base := f.charZero
  cases hV
  have : AlgebraicGeometry.Smooth T.stratum_inclusion := by assumption
  exact ideal_sheaf_smooth_resolution.support_val_comap T.stratum_inclusion (CommRingCat.ofHom f) T.ideal y

private theorem smooth_base_change_comap_fiber_commutes
    {k L : Type u} [Field k] [Field L]
    {X Y : Scheme.{u}} (ideal_comap_inl : X ⟶ Spec (CommRingCat.of k))
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth ideal_comap_inl] [AlgebraicGeometry.Smooth indexed_family_pullback_along_sigma]
    (f : k →+* L) (q : Y ⟶ X)
    (hq : IsPullback q indexed_family_pullback_along_sigma ideal_comap_inl (spec_map_of_field_hom k L f))
    (I : X.IdealSheafData) (r : ℕ) :
    iterated_integral_closure L indexed_family_pullback_along_sigma r (I.comap q)
      = (iterated_integral_closure k ideal_comap_inl r I).comap q := by
  have hspec : spec_map_of_field_hom k L f = Spec.map (CommRingCat.ofHom f) := rfl
  rw [hspec] at hq
  obtain ⟨e, hfst, hsnd⟩ :
      ∃ e : Y ≅ pullback ideal_comap_inl (Spec.map (CommRingCat.ofHom f)),
        e.hom ≫ pullback.fst ideal_comap_inl (Spec.map (CommRingCat.ofHom f)) = q ∧
          e.hom ≫ pullback.snd ideal_comap_inl (Spec.map (CommRingCat.ofHom f)) = indexed_family_pullback_along_sigma :=
    ⟨hq.isoPullback, hq.isoPullback_hom_fst, hq.isoPullback_hom_snd⟩
  clear hq
  subst hfst
  subst hsnd
  have : AlgebraicGeometry.Smooth e.hom := inferInstance
  have key := smooth_jacobian_base_change ideal_comap_inl (CommRingCat.ofHom f) r I
  have h2 := smooth_rank_stratification_comap L
      (pullback.snd ideal_comap_inl (Spec.map (CommRingCat.ofHom f))) e.hom r
      (I.comap (pullback.fst ideal_comap_inl (Spec.map (CommRingCat.ofHom f))))
  have hc1 : I.comap (e.hom ≫ pullback.fst ideal_comap_inl (Spec.map (CommRingCat.ofHom f)))
      = (I.comap (pullback.fst ideal_comap_inl (Spec.map (CommRingCat.ofHom f)))).comap e.hom := by
    simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  have norm_inv_two_complex_le_one : (iterated_integral_closure k ideal_comap_inl r I).comap
        (e.hom ≫ pullback.fst ideal_comap_inl (Spec.map (CommRingCat.ofHom f)))
      = ((iterated_integral_closure k ideal_comap_inl r I).comap
          (pullback.fst ideal_comap_inl (Spec.map (CommRingCat.ofHom f)))).comap e.hom := by
    simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  rw [hc1, norm_inv_two_complex_le_one, h2, key]

theorem derivative_comap_commutes_alias : derivative_comap_commutes.{u} := by
  unfold derivative_comap_commutes
  intros
  apply smooth_base_change_comap_fiber_commutes <;> assumption

theorem locally_finite_type_preserves_property (T : torsion_data.{u}) (hV : T.good_hypotheses)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (T.base_change_along_field_ext K f).stratum_inclusion)
    (hB : T.finite_type_multiplicity_condition hV.locally_finite_type_13) :
    (T.base_change_along_field_ext K f).finite_type_multiplicity_condition hft := by
  have : CharZero T.base := f.charZero
  have h_intro_135 : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion := hV.locally_finite_type_13
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth T.stratum_inclusion := by
    clear hB
    cases hV
    assumption
  have h_intro_bound_4 : AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd T.stratum_inclusion
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f))) := hft
  have hB' : ideal_sheaf_smooth_resolution.ideal_sheaf_power_condition T.base T.stratum_inclusion T.ideal T.mult := hB
  have hgoal : ideal_sheaf_smooth_resolution.ideal_sheaf_power_condition K
      (CategoryTheory.Limits.pullback.snd T.stratum_inclusion
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)))
      (T.ideal.comap (CategoryTheory.Limits.pullback.fst T.stratum_inclusion
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)))) T.mult := by
    apply ideal_sheaf_smooth_resolution.ideal_sheaf_power_condition_intro
    intro i hi
    rw [ideal_sheaf_smooth_resolution.smooth_jacobian_base_change (L := K) T.stratum_inclusion
        (CommRingCat.ofHom f) i T.ideal,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
    apply AlgebraicGeometry.Scheme.IdealSheafData.comap_mono
    exact ideal_sheaf_smooth_resolution.ideal_sheaf_power_condition.two_pow_q_le_C T.base T.stratum_inclusion hB' hi
  exact hgoal

theorem ideal_sheaf_data_top_eq_top : blowup_boundary_convergence.preserved_prop.{u} := by
  intro T hV
  have key : ∀ L : List T.scheme.IdealSheafData,
      torsion_data.equivalent_non_top T.boundary L → (T.set_boundary L).good_hypotheses := by
    intro L hL
    have hL' := hL.symm
    apply torsion_data.trivial_instance_boundary_preservation <;> assumption
  rw [divisor_cover_construction.remove_top_boundary_unfold]
  apply key
  rw [torsion_data.equivalent_non_top_iff]
  simp [torsion_data.filter_non_top, List.filter_filter]
  congr 1
  funext D
  by_cases hD : D = ⊤ <;> simp [hD]

private theorem filter_nontrivial_cons_top {X : Scheme.{u}}
    (L : List X.IdealSheafData) :
    ideal_sheaf_smooth_resolution.filter_non_top_ideals_ideal_sheaf_smooth_resolution ((⊤ : X.IdealSheafData) :: L) = ideal_sheaf_smooth_resolution.filter_non_top_ideals_ideal_sheaf_smooth_resolution L := by
  simp [ideal_sheaf_smooth_resolution.filter_non_top_ideals_ideal_sheaf_smooth_resolution]

private theorem normalize_cons_nontrivial {X : Scheme.{u}}
    {D : X.IdealSheafData} (hD : D ≠ ⊤) (L : List X.IdealSheafData) :
    ideal_sheaf_smooth_resolution.filter_non_top_ideals_ideal_sheaf_smooth_resolution (D :: L) = D :: ideal_sheaf_smooth_resolution.filter_non_top_ideals_ideal_sheaf_smooth_resolution L := by
  simp [ideal_sheaf_smooth_resolution.filter_non_top_ideals_ideal_sheaf_smooth_resolution, hD]

private theorem normalize_filter_eq_normalize {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤)
    (p : X.IdealSheafData → Bool)
    (hp : ∀ D : X.IdealSheafData, p D = false → D = ⊤)
    (R : List Y.IdealSheafData) (L : List X.IdealSheafData) :
    ideal_sheaf_smooth_resolution.filter_non_top_ideals_ideal_sheaf_smooth_resolution (List.map f (List.filter p L) ++ R)
      = ideal_sheaf_smooth_resolution.filter_non_top_ideals_ideal_sheaf_smooth_resolution (List.map f L ++ R) := by
  induction L with
  | nil => rfl
  | cons D L ih =>
      by_cases h_dvd_discr : p D = true
      · rw [List.filter_cons, if_pos h_dvd_discr, List.map_cons, List.map_cons,
          List.cons_append, List.cons_append]
        by_cases nat_degree_eq_d : f D = ⊤
        · rw [nat_degree_eq_d, filter_nontrivial_cons_top, filter_nontrivial_cons_top]
          exact ih
        · rw [normalize_cons_nontrivial nat_degree_eq_d, normalize_cons_nontrivial nat_degree_eq_d, ih]
      · have galois_stab_snd : D = ⊤ := hp D (by simpa using h_dvd_discr)
        rw [List.filter_cons, if_neg h_dvd_discr, List.map_cons, List.cons_append, galois_stab_snd, hf,
          filter_nontrivial_cons_top]
        exact ih

private theorem normalize_filter_elementwise {X : Scheme.{u}}
    (d : scheme_tower X) (p : X.IdealSheafData → Bool)
    (hp : ∀ D : X.IdealSheafData, p D = false → D = ⊤)
    (L : List X.IdealSheafData) (i : ℕ) :
    ideal_sheaf_smooth_resolution.filter_non_top_ideals_ideal_sheaf_smooth_resolution (d.iterated_boundary_list (List.filter p L) i)
      = ideal_sheaf_smooth_resolution.filter_non_top_ideals_ideal_sheaf_smooth_resolution (d.iterated_boundary_list L i) := by
  rw [scheme_tower.decomposition_tower_diagram_isomorphism d (List.filter p L) i,
    scheme_tower.decomposition_tower_diagram_isomorphism d L i]
  exact normalize_filter_eq_normalize (d.map_3 i)
    (d.filtration_obj_top_is_top i) p hp (d.iterated_boundary_list [] i) L

theorem boundary_condition_transfer (T : torsion_data.{u}) (_hV : T.good_hypotheses)
    (d : scheme_tower T.scheme) (I : T.scheme.IdealSheafData) (m : ℕ)
    (h : d.tower_conditions T.stratum_inclusion I m (divisor_cover_construction.remove_top_boundary T).boundary) :
    d.tower_conditions T.stratum_inclusion I m T.boundary := by
  refine ⟨h.exists_mth_root_in_idele_group, h.h_tower_cond, h.boundary_chart_smooth_morphism, ?_⟩
  intro i hi
  have key : ideal_sheaf_smooth_resolution.filter_non_top_ideals_ideal_sheaf_smooth_resolution (d.iterated_boundary_list (divisor_cover_construction.remove_top_boundary T).boundary i)
      = ideal_sheaf_smooth_resolution.filter_non_top_ideals_ideal_sheaf_smooth_resolution (d.iterated_boundary_list T.boundary i) := by
    rw [divisor_cover_construction.remove_top_boundary_boundary_eq]
    refine normalize_filter_elementwise d _ ?_ T.boundary i
    intro D hD
    simpa using hD
  exact relative_property_invariant_under_filter _ _ _ _ key (h.boundary_chart_satisfies_condition i hi)

theorem boundary_transfer_prop_smooth_base_change_3 : blowup_boundary_convergence.boundary_transfer_prop_blowup_boundary_convergence.{u} := by
  intro T hV d h
  exact boundary_condition_transfer T hV d T.ideal T.mult h

theorem local_property_prop_smooth_base_change_3 : local_property_prop_ideal_sheaf_smooth_resolution.{u} := by
  intro k _ W p N μ Mem Z h
  exact ideal_sheaf_smooth_resolution.ideal_sheaf_relation_aux.ideal_sheaf_relation_aux_intro (fun z _ => (h z).choose)
    (fun z _ => (h z).choose_spec.1) (fun z _ => (h z).choose_spec.2)

theorem pullback_preserves_log_canonical_smooth_base_change_3 : pullback_preserves_log_canonical_ideal_sheaf_smooth_resolution.{u} := by
  unfold ideal_sheaf_smooth_resolution.pullback_preserves_log_canonical_ideal_sheaf_smooth_resolution
  intros
  exact ideal_sheaf_smooth_resolution.smooth_pullback_ideal_sheaf_data _ _ _
      (ideal_sheaf_smooth_resolution.singleton_support _ _ (by assumption)) _
      (List.mem_singleton_self _)

theorem local_covering_condition_preserved_under_smooth_pullback : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_3.{u} :=
  implies_main_result_ideal_sheaf_smooth_resolution pullback_preserves_log_canonical_smooth_base_change_3.{u}

theorem etale_pullback_stability_of_ideal_sheaf_data : ideal_sheaf_data_etale_pullback_stability.{u} := by
  unfold ideal_sheaf_data_etale_pullback_stability
  intros
  apply ideal_sheaf_smooth_resolution.ideal_sheaf_local_covering_condition.preserved_under_etale_pullback
  assumption

private theorem smooth_truncation_bound (htf : all_hypotheses_bundle_ideal_sheaf_smooth_resolution.{u})
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : ideal_sheaf_smooth_resolution.ideal_sheaf_bounded_and_nonvanishing I m) :
    ideal_sheaf_smooth_resolution.ideal_sheaf_convergence_condition k p (ideal_sheaf_smooth_resolution.optimal_ideal_sheaf k p I m) (ideal_sheaf_smooth_resolution.factorial_times_lcm m) := by
  apply ideal_sheaf_smooth_resolution.ideal_sheaf_convergence_backward
  rw [ideal_sheaf_smooth_resolution.iterate_ideal_sheaf_op_unfold, ideal_sheaf_smooth_resolution.optimal_ideal_sheaf_unfold]
  exact htf.product_bound_property_holds k X p I m hm hmax
    (ideal_sheaf_smooth_resolution.factorial_times_lcm m) (ideal_sheaf_smooth_resolution.mult_positive m)

theorem ideal_sheaf_convergence_under_hypotheses (htf : all_hypotheses_bundle_ideal_sheaf_smooth_resolution.{u}) :
    boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_2.{u} := by
  unfold ideal_sheaf_smooth_resolution.boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_2
  intros
  apply smooth_truncation_bound htf
  all_goals assumption

theorem closed_immersion_preserves (T : torsion_data.{u}) (hV : T.good_hypotheses)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hD : ideal_sheaf_smooth_over_field T.stratum_inclusion (Scheme.Hom.ker e)) :
    (T.set_boundary [Scheme.Hom.ker e]).good_hypotheses := by
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth T.stratum_inclusion := by
    cases hV
    assumption
  have hcz : CharZero T.base := by
    cases hV
    assumption
  have h_regular_embedding_2 : ideal_sheaf_smooth_resolution.tale_covering_condition T.stratum_inclusion [Scheme.Hom.ker e] :=
    ideal_sheaf_smooth_resolution.singleton_support T.stratum_inclusion (Scheme.Hom.ker e) hD
  cases hV
  constructor <;> assumption

private theorem normalize_list_eq {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ideal_sheaf_smooth_resolution.blowup_boundary_convergence.filter_non_top_ideals_blowup_boundary_convergence L = ideal_sheaf_smooth_resolution.torsion_data.filter_non_top L := by
  unfold ideal_sheaf_smooth_resolution.blowup_boundary_convergence.filter_non_top_ideals_blowup_boundary_convergence ideal_sheaf_smooth_resolution.torsion_data.filter_non_top
  congr 1
  funext D
  by_cases hD : D = ⊤ <;> simp [hD]

private theorem smooth_morphism_eq (S : ideal_sheaf_smooth_resolution.torsion_data.{u})
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q] :
    ideal_sheaf_smooth_resolution.blowup_boundary_convergence.blowup_along_filtered_boundary S q = ideal_sheaf_smooth_resolution.stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q := by
  unfold ideal_sheaf_smooth_resolution.blowup_boundary_convergence.blowup_along_filtered_boundary ideal_sheaf_smooth_resolution.stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list
  rw [normalize_list_eq]
  rfl

theorem main_existence_result_smooth_base_change_3 (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) :
    blowup_boundary_convergence.stratification_lift_equality hinv P A := by
  unfold ideal_sheaf_smooth_resolution.blowup_boundary_convergence.stratification_lift_equality
  intro h_nonzero_points_sum opaque_X_property_from_group_data h_one_le_mul h_sieve_bound_2 hmono B hspec hshift T T' wronskian_vanishing_membership p_dim S hV hO h_dim_eq_sd H hH tale_covering_cond_4 w_mem
    X' q aeval_homogeneous_scaling_span_integrality_transcendence hV' dim_formula h_apply_27 tale_covering_cond_5
  have : AlgebraicGeometry.Smooth q := aeval_homogeneous_scaling_span_integrality_transcendence
  have heq : ideal_sheaf_smooth_resolution.blowup_boundary_convergence.blowup_along_filtered_boundary S q = ideal_sheaf_smooth_resolution.stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q :=
    smooth_morphism_eq S q
  have hV2 : (ideal_sheaf_smooth_resolution.stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).good_hypotheses := by
    rw [← heq]; exact hV'
  have h_endomorphism_preserves_filtration : (ideal_sheaf_smooth_resolution.stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).dim ≤ T'.dim := by
    rw [← heq]; exact dim_formula
  have h_coeff_vanishes_3 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (ideal_sheaf_smooth_resolution.stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion],
      ideal_sheaf_smooth_resolution.ideal_sheaf_local_covering_condition (ideal_sheaf_smooth_resolution.stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).base
        (ideal_sheaf_smooth_resolution.stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion (ideal_sheaf_smooth_resolution.stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).ideal
        (ideal_sheaf_smooth_resolution.stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).mult (H.comap q) := by
    intro inst
    have h_lft : AlgebraicGeometry.LocallyOfFiniteType
        (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.blowup_along_filtered_boundary S q).stratum_inclusion := inst
    exact ideal_sheaf_smooth_resolution.blowup_boundary_convergence.ideal_sheaf_data_transport_single heq.symm inst h_lft
      (H.comap q) (H.comap q) HEq.rfl h_apply_27
  have h_tale_covering_2 : ideal_sheaf_smooth_resolution.tale_covering_condition (ideal_sheaf_smooth_resolution.stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion
      [H.comap q] :=
    ideal_sheaf_smooth_resolution.blowup_boundary_convergence.ideal_sheaf_data_transport_list heq.symm [H.comap q] [H.comap q]
      HEq.rfl tale_covering_cond_5
  have log_bound_2 := ideal_sheaf_smooth_resolution.blowup_boundary_convergence.smooth_morphism_compatibility_general.{u, u} h_nonzero_points_sum
    opaque_X_property_from_group_data h_one_le_mul h_sieve_bound_2 hinv P hmono A B hspec hshift T T' wronskian_vanishing_membership p_dim S hV hO h_dim_eq_sd w_mem H hH tale_covering_cond_4 q hV2
    h_endomorphism_preserves_filtration h_coeff_vanishes_3 h_tale_covering_2
  have reduce_polynomial_identity_to_S : (ideal_sheaf_smooth_resolution.divisor_cover_construction.boundary_with_ideal_sheaf hinv T'
        (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.constant_family_selector A T')
        (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.blowup_along_filtered_boundary S q) (H.comap q)).to_ideal_sheaf_data.toblowup_sequence
      = (ideal_sheaf_smooth_resolution.divisor_cover_construction.boundary_with_ideal_sheaf hinv T' (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.constant_family_selector A T')
        (ideal_sheaf_smooth_resolution.stratified_ideal_sheaf_list.ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) (H.comap q)).to_ideal_sheaf_data.toblowup_sequence :=
    eq_of_heq (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.heq_under_scheme_eq hinv T'
      (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.constant_family_selector A T') heq (H.comap q) (H.comap q) HEq.rfl)
  exact Eq.mpr (congrArg (fun z => ideal_sheaf_smooth_resolution.stratification_lift q z
    (ideal_sheaf_smooth_resolution.divisor_cover_construction.boundary_with_ideal_sheaf hinv T (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.constant_family_selector A T) S
      H).to_ideal_sheaf_data.toblowup_sequence) reduce_polynomial_identity_to_S) log_bound_2

theorem auxiliary_global_property : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ideal_sheaf_smooth_resolution.smooth_ideal_main_results.chain_ideal_extension_holds.{u}
  · exact ideal_sheaf_smooth_resolution.smooth_ideal_main_results.ideal_membership_from_center_support
  · exact ideal_sheaf_smooth_resolution.smooth_ideal_main_results.multiplicity_comap_smooth_smooth_ideal_main_results
  · intro V W f hf hN hdim
    have : AlgebraicGeometry.Etale f := hf
    have : AlgebraicGeometry.IsLocallyNoetherian W := hN
    exact ideal_sheaf_smooth_resolution.etale_dim_le_of_finite_dim f hdim
  · exact ideal_sheaf_smooth_resolution.smooth_ideal_main_results.locally_noetherian_in_tower
  · exact ideal_sheaf_smooth_resolution.smooth_ideal_main_results.main_result_191.{u}
  · exact ideal_sheaf_smooth_resolution.smooth_ideal_main_results.smooth_subscheme_support_ordering
  · exact tale_localization_existence_alias.{u}
  · exact ideal_sheaf_smooth_resolution.smooth_ideal_main_results.tower_morphism_implies
  · intro T hV Y q h aeval_homogeneous_scaling_span_integrality_transcendence hqc hq
    have : AlgebraicGeometry.Smooth h := aeval_homogeneous_scaling_span_integrality_transcendence
    have : AlgebraicGeometry.QuasiCompact q := hqc
    exact torsion_data.smooth_pullback_preserves_property T hV Y q h hq

theorem auxiliary_bound_property_smooth_base_change_3 : inductive_hypothesis_for_resolution.{u} :=
  ideal_sheaf_smooth_resolution.inductive_hypothesis_resolution.main_theorem_from_hpb.{u} all_hypotheses_bundle_alias.{u} ideal_sheaf_smooth_resolution.holds_ideal_sheaf_smooth_resolution_2.{u}
    ci_implies.{u}

theorem predicate_dependent_property (P : ℕ → Prop) : fiber_preservation_property.{u} P := by
  unfold ideal_sheaf_smooth_resolution.fiber_preservation_property
  intro T L _ _ f hV hP hO hB
  have : CharZero T.base := f.charZero
  refine ⟨torsion_data.good_hypotheses_preserved_under_base_change T hV L f, ?_, ?_, ?_⟩
  · rw [torsion_data.dimension_preserved_under_base_change T hV L f]
    exact hP
  · intro y
    have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth T.stratum_inclusion := by
      cases hV
      assumption
    have := aeval_homogeneous_scaling_span_integrality_transcendence
    have key := ideal_sheaf_smooth_resolution.support_val_comap (k := T.base) (L := L) T.stratum_inclusion
      (CommRingCat.ofHom f) T.ideal y
    exact key.trans_le (hO _)
  · intro hft
    exact locally_finite_type_preserves_property T hV L f hft (hB _)

theorem bounded_degree_convergence (hinv : ideal_sheaf_data_compat_class.{u}) (n : ℕ)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (gauss_valuation_on_polynomials : ∀ j : ℕ, boundary_step_inductive_hypothesis (fun d => d ≤ n) j (A j) L) :
    blowup_boundary_convergence.inductive_hypothesis_for_resolution hinv (fun d => d ≤ n) A := by
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ n → a ≤ n := fun _ _ hab hb => le_trans hab hb
  have h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u} := auxiliary_bound_property_smooth_base_change_3
  have opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u} := auxiliary_global_property
  have hopen : ∀ (k : Type u) [Field k], ideal_sheaf_smooth_resolution.ideal_sheaf_open_immersion_class k :=
    fun k inst => @ideal_sheaf_smooth_resolution.ideal_sheaf_open_immersion_over_field k inst
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T h i hi
    exact ideal_sheaf_smooth_resolution.stratification_ideal_multiplicity.centers_non_top_top_level h_nonzero_points_sum hinv (fun d => d ≤ n) hmono A L
      gauss_valuation_on_polynomials T h i hi
  · intro T h h_nonzero_conductor i hi
    exact ideal_sheaf_smooth_resolution.stratification_ideal_multiplicity.stepwise_from_tower h_nonzero_points_sum hopen hinv
      (fun d => d ≤ n) hmono A L gauss_valuation_on_polynomials T h h_nonzero_conductor i hi
  · intro T h
    exact ideal_sheaf_smooth_resolution.smooth_pullback_recursive_construction.valid_scheme_recursive_construction_exists h_nonzero_points_sum opaque_X_property_from_group_data hinv
      (fun d => d ≤ n) hmono A L gauss_valuation_on_polynomials
      (ideal_sheaf_convergence_under_hypotheses all_hypotheses_bundle_alias.{u}) local_covering_condition_preserved_under_smooth_pullback.{u} T h
  · intro T h homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_nonzero_conductor Y q e explicit_5x5_matrix _hq hD J h_poly_eval_bound left_kernel_of_one_minus_eps
    have : AlgebraicGeometry.IsClosedImmersion e := explicit_5x5_matrix
    exact ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.tower_lift_pullback_ideal h_nonzero_points_sum opaque_X_property_from_group_data hinv
      (fun d => d ≤ n) hmono A L gauss_valuation_on_polynomials T h homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_nonzero_conductor e hD J left_kernel_of_one_minus_eps
      (closed_immersion_preserves T h.valid e hD)
  · intro T h
    exact ideal_sheaf_smooth_resolution.stratification_ideal_multiplicity.char_ideal_empty_top_level h_nonzero_points_sum hinv (fun d => d ≤ n) hmono
      A L gauss_valuation_on_polynomials T h

theorem main_refinement_property (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) :
    blowup_boundary_convergence.boundary_condition_prop hinv P A := by
  unfold ideal_sheaf_smooth_resolution.blowup_boundary_convergence.boundary_condition_prop
  intro T h d hd
  have frame_derivative_formula : T.good_hypotheses := h.valid
  have hcz : CharZero T.base := by
    cases frame_derivative_formula
    assumption
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth T.stratum_inclusion := by
    cases frame_derivative_formula
    assumption
  have h_intro_135 : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion := frame_derivative_formula.locally_finite_type_13
  have hsurj : AlgebraicGeometry.Surjective (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_transition_morphism T frame_derivative_formula) :=
    ideal_sheaf_smooth_resolution.blowup_boundary_convergence.valid_construction_is_surjective all_hypotheses_bundle_alias.{u} T h
  have open_immersion_iso : ideal_sheaf_smooth_resolution.blowup_boundary_convergence.pointwise_open_immersion
      (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_transition_morphism T frame_derivative_formula) :=
    ideal_sheaf_smooth_resolution.open_cover_pullback.thickening_map_is_quasi_compact T frame_derivative_formula
  have h_nonzero_conductor : 1 ≤ ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.multiplicity_index T := ideal_sheaf_smooth_resolution.mult_positive T.mult
  have h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u} := auxiliary_bound_property_smooth_base_change_3
  have h_pos_zero_two := ideal_sheaf_smooth_resolution.blowup_boundary_convergence.locally_noetherian_divisor_and_chain hinv A h_nonzero_points_sum T h d hd
  have hmax : ideal_sheaf_smooth_resolution.ideal_sheaf_bounded_and_nonvanishing T.ideal T.mult :=
    ⟨(ideal_sheaf_smooth_resolution.ideal_sheaf_bounded_by_iff T.ideal T.mult).2 h.invariant_preservation_second, h.vanishing_set_nonempty⟩
  have key := ideal_sheaf_smooth_resolution.main_divisor_property hinv P A T h open_immersion_iso h_nonzero_conductor d hd h_pos_zero_two.1 h_pos_zero_two.2
    (fun D i hi =>
      ideal_sheaf_smooth_resolution.blowup_boundary_convergence.composition_preserves_property_blowup_boundary_convergence hinv A T h d D i hi)
  have terminal_lift_top : ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.ideal_sup_weighted_product T frame_derivative_formula
      = ideal_sheaf_smooth_resolution.optimal_ideal_sheaf T.base T.stratum_inclusion T.ideal T.mult :=
    ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.equals_construction T frame_derivative_formula
  have htm : ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.multiplicity_index T = ideal_sheaf_smooth_resolution.factorial_times_lcm T.mult := rfl
  have graded_eigenvector_fixed : d.tower_conditions T.stratum_inclusion (ideal_sheaf_smooth_resolution.optimal_ideal_sheaf T.base T.stratum_inclusion T.ideal T.mult)
      (ideal_sheaf_smooth_resolution.factorial_times_lcm T.mult) T.boundary := by
    rw [← terminal_lift_top, ← htm]
    exact key
  exact ((all_hypotheses_bundle_alias.{u}.smooth_boundary_compatibility_ideal_sheaf_smooth_resolution_3 T.base T.scheme T.stratum_inclusion T.ideal T.mult
    frame_derivative_formula.one_le_mult hmax T.boundary d).1).mpr graded_eigenvector_fixed

private theorem private_predicate_property (P : ℕ → Prop) :
    blowup_boundary_convergence.surjective_flat_prop.{u} P := by
  intro T h
  exact ⟨blowup_boundary_convergence.valid_construction_is_surjective all_hypotheses_bundle_alias.{u} T h,
    blowup_boundary_convergence.valid_construction_is_flat T h⟩

private theorem pullback_snd_stable_under_base_change_smooth_base_change_3
    {P : CategoryTheory.MorphismProperty Scheme.{u}}
    [CategoryTheory.MorphismProperty.IsStableUnderBaseChange P]
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (hf : P f) :
    P (pullback.snd f g) :=
  CategoryTheory.MorphismProperty.of_isPullback (P := P)
    (CategoryTheory.IsPullback.of_hasPullback f g) hf

private theorem pullback_fst_stable_under_base_change_smooth_base_change_3
    {P : CategoryTheory.MorphismProperty Scheme.{u}}
    [CategoryTheory.MorphismProperty.IsStableUnderBaseChange P]
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (hg : P g) :
    P (pullback.fst f g) :=
  CategoryTheory.MorphismProperty.of_isPullback (P := P)
    (CategoryTheory.IsPullback.of_hasPullback f g).flip hg

theorem tower_comparison_via_field_extension
    (hinv : ideal_sheaf_data_compat_class.{u}) (n : ℕ) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (gauss_valuation_on_polynomials : ∀ j : ℕ, boundary_step_inductive_hypothesis (fun d => d ≤ n) j (A j) L)
    (T : torsion_data.{u}) (hV : T.good_hypotheses) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData)
    (hE : torsion_data.equivalent_non_top (T.base_change_along_field_ext K f).boundary E')
    (hV' : ((T.base_change_along_field_ext K f).set_boundary E').good_hypotheses)
    (hP' : ((T.base_change_along_field_ext K f).set_boundary E').dim ≤ n) :
    morphism_respects_complexes (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base K f))
      (blowup_boundary_convergence.apply_inverse_to_family hinv A
        ((T.base_change_along_field_ext K f).set_boundary E')).toblowup_sequence
      (blowup_boundary_convergence.apply_inverse_to_family hinv A T).toblowup_sequence := by
  have hcz : CharZero T.base := f.charZero
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth T.stratum_inclusion := by
    cases hV
    assumption
  have h_spec_flat : AlgebraicGeometry.Flat (spec_map_of_field_hom T.base K f) := inferInstance
  have homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat
      (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base K f)) :=
    pullback_fst_stable_under_base_change_smooth_base_change_3 (P := @AlgebraicGeometry.Flat.{u}) _ _ h_spec_flat
  have h_add_order_eq_n : ∀ x : ↥((T.base_change_along_field_ext K f).set_boundary E').scheme,
      ideal_sheaf_order ((T.base_change_along_field_ext K f).set_boundary E').ideal x
        = ideal_sheaf_order T.ideal ((pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base K f)) x) :=
    ideal_sheaf_smooth_resolution.support_val_comap T.stratum_inclusion (CommRingCat.ofHom f) T.ideal
  have spec_compact : ideal_sheaf_vanishing_set ((T.base_change_along_field_ext K f).set_boundary E').ideal
      ((T.base_change_along_field_ext K f).set_boundary E').mult
      = (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base K f)) ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult :=
    ideal_sheaf_smooth_resolution.support_comap_preimage T.stratum_inclusion (CommRingCat.ofHom f) T.ideal T.mult
  have h_formally_smooth_8 : ∀ x : ↥((T.base_change_along_field_ext K f).set_boundary E').scheme,
      ideal_sheaf_order ((T.base_change_along_field_ext K f).set_boundary E').ideal x
        ≤ ((((T.base_change_along_field_ext K f).set_boundary E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [h_add_order_eq_n x]
    exact hO _
  by_cases hemp : ideal_sheaf_vanishing_set T.ideal T.mult = ∅
  · have h_sheaf_vanishing : ideal_sheaf_vanishing_set ((T.base_change_along_field_ext K f).set_boundary E').ideal
        ((T.base_change_along_field_ext K f).set_boundary E').mult = ∅ := by
      rw [spec_compact, hemp]
      exact Set.preimage_empty
    refine ideal_sheaf_smooth_resolution.morphism_respects_complexes.respects_complex_length_zero _ _ _ ?_ ?_
    · exact ideal_sheaf_smooth_resolution.blowup_boundary_convergence.empty_vanishing_implies_zero_length hinv (fun d => d ≤ n) A
        ((T.base_change_along_field_ext K f).set_boundary E') hV' hP' h_formally_smooth_8 h_sheaf_vanishing
    · exact ideal_sheaf_smooth_resolution.blowup_boundary_convergence.empty_vanishing_implies_zero_length hinv (fun d => d ≤ n) A
        T hV hP hO hemp
  · have kernel_nonzero : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hyp : blowup_boundary_convergence.valid_induction_hypothesis (fun d => d ≤ n) T := ⟨hP, hO, kernel_nonzero, hV⟩
    have ideal_sheaf_boundary : (ideal_sheaf_vanishing_set ((T.base_change_along_field_ext K f).set_boundary E').ideal
        ((T.base_change_along_field_ext K f).set_boundary E').mult).Nonempty := by
      rw [spec_compact]
      exact Set.Nonempty.preimage kernel_nonzero
        (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.pullback_fst_surjective_fiber_pullback_ideal_sheaf T K f).1
    have quad_form_bounds : blowup_boundary_convergence.valid_induction_hypothesis (fun d => d ≤ n)
        ((T.base_change_along_field_ext K f).set_boundary E') := ⟨hP', h_formally_smooth_8, ideal_sheaf_boundary, hV'⟩
    have good_hypotheses_13 : (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T).good_hypotheses := ideal_sheaf_data_top_eq_top.{u} T hV
    have blowup_valuation_bounds : blowup_boundary_convergence.valid_induction_hypothesis (fun d => d ≤ n) (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) :=
      hyp.ideal_sheaf_data_top_eq_top ideal_sheaf_data_top_eq_top.{u}
    have h_remove_top_boundary : ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary ((T.base_change_along_field_ext K f).set_boundary E')
        = (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T).base_change_along_field_ext K
            (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe T K f) :=
      ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.boundary_evaluation_fiber_compat T K f E' hE
    have quadratic_form_bounds_4 : blowup_boundary_convergence.valid_induction_hypothesis (fun d => d ≤ n)
        ((ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T).base_change_along_field_ext K
          (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe T K f)) := by
      rw [← h_remove_top_boundary]
      exact quad_form_bounds.ideal_sheaf_data_top_eq_top ideal_sheaf_data_top_eq_top.{u}
    have h_endo_preserves_filtration : ((ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T).base_change_along_field_ext K
        (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe T K f)).good_hypotheses := quadratic_form_bounds_4.valid
    have h_etale_chart_2 : (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_chart_object
        ((ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T).base_change_along_field_ext K
          (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe T K f)) h_endo_preserves_filtration).good_hypotheses :=
      ideal_sheaf_smooth_resolution.stratification_ideal_multiplicity.restricted_stratum_nonempty auxiliary_bound_property_smooth_base_change_3 (fun d => d ≤ n) _ quadratic_form_bounds_4
    have h_proportionality : (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_chart_object (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T)
        good_hypotheses_13).good_hypotheses :=
      ideal_sheaf_smooth_resolution.stratification_ideal_multiplicity.restricted_stratum_nonempty auxiliary_bound_property_smooth_base_change_3 (fun d => d ≤ n) _ blowup_valuation_bounds
    have atlas_chart_object_2 : ((ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_chart_object (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T)
        good_hypotheses_13).base_change_along_field_ext K
          (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe_local (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13 K
            (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe T K f))).good_hypotheses :=
      torsion_data.good_hypotheses_preserved_under_base_change _ h_proportionality K
        (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe_local (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13 K
          (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe T K f))
    have h_n_le_d : AlgebraicGeometry.IsNoetherian
        (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_chart_object
          ((ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T).base_change_along_field_ext K
            (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe T K f)) h_endo_preserves_filtration).scheme := h_etale_chart_2.noetherian_scheme_from_condition
    have cost_bound_scaled : AlgebraicGeometry.IsNoetherian
        ((ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_chart_object (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13).base_change_along_field_ext K
          (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe_local (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13 K
            (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe T K f))).scheme := atlas_chart_object_2.noetherian_scheme_from_condition
    have h_quasi_compact_16 : AlgebraicGeometry.QuasiCompact
        (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_transition_morphism
          ((ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T).base_change_along_field_ext K
            (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe T K f)) h_endo_preserves_filtration) := by
      constructor
      intro U hU threshold_bound_indexing_construction
      have hns : TopologicalSpace.NoetherianSpace
          ↥(ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_chart_object
            ((ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T).base_change_along_field_ext K
              (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe T K f)) h_endo_preserves_filtration).scheme := inferInstance
      exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
    have h_quasi_compact_21 : AlgebraicGeometry.QuasiCompact
        ((ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_chart_object (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13).base_change_along_field_ext K
          (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe_local (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13 K
            (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe T K f))).stratum_inclusion := by
      constructor
      intro U hU threshold_bound_indexing_construction
      have hns : TopologicalSpace.NoetherianSpace
          ↥((ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_chart_object (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T)
              good_hypotheses_13).base_change_along_field_ext K
            (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe_local (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13 K
              (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe T K f))).scheme := inferInstance
      exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
    have h_quasi_compact_18 : AlgebraicGeometry.QuasiCompact
        (pullback.snd
          (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_transition_morphism
            ((ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T).base_change_along_field_ext K
              (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe T K f)) h_endo_preserves_filtration)
          (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.fiber_scheme_lift_morphism (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13 K
            (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe T K f))) :=
      pullback_snd_stable_under_base_change_smooth_base_change_3 (P := @AlgebraicGeometry.QuasiCompact.{u}) _ _
        h_quasi_compact_16
    have h_etale_8 : AlgebraicGeometry.Etale
        (pullback.snd
          (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_transition_morphism
            ((ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T).base_change_along_field_ext K
              (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe T K f)) h_endo_preserves_filtration)
          (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.fiber_scheme_lift_morphism (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13 K
            (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe T K f))) :=
      pullback_snd_stable_under_base_change_smooth_base_change_3 (P := @AlgebraicGeometry.Etale.{u}) _ _
        inferInstance
    have h_dim_2 : ((ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_chart_object (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T)
        good_hypotheses_13).base_change_along_field_ext K
          (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe_local (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13 K
            (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe T K f))).dim ≤ (T.base_change_along_field_ext K f).dim := by
      rw [torsion_data.dimension_preserved_under_base_change _ h_proportionality, torsion_data.dimension_preserved_under_base_change T hV]
      have h1 := ideal_sheaf_smooth_resolution.open_cover_pullback.restricted_scheme_dim_le_total (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13
      rw [ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary_dim] at h1
      exact h1
    have h_dim_eq := ideal_sheaf_smooth_resolution.etale_dim_le_of_finite_dim
      (pullback.snd
        (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_transition_morphism
          ((ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T).base_change_along_field_ext K
            (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe T K f)) h_endo_preserves_filtration)
        (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.fiber_scheme_lift_morphism (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13 K
          (ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ring_hom_coe T K f)))
      atlas_chart_object_2.scheme_krull_dim_lt_top
    exact ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.fiber_relation_main_result
      auxiliary_bound_property_smooth_base_change_3 auxiliary_global_property (ideal_sheaf_convergence_under_hypotheses all_hypotheses_bundle_alias.{u})
      local_covering_condition_preserved_under_smooth_pullback.{u} derivative_comap_commutes_alias.{u} fiber_index_prop_alias.{u} ideal_pullback_compat_alias.{u}
      ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.ideal_sheaf_pullback_preservation.{u} hinv (fun d => d ≤ n)
      (fun _ _ hab hb => le_trans hab hb) A L gauss_valuation_on_polynomials (predicate_dependent_property (fun d => d ≤ n))
      (bounded_degree_convergence hinv n A L gauss_valuation_on_polynomials) (main_refinement_property hinv (fun d => d ≤ n) A)
      (private_predicate_property (fun d => d ≤ n)) ideal_sheaf_data_top_eq_top.{u} boundary_transfer_prop_smooth_base_change_3.{u}
      T hV hP hO K f E' hE hV' hP' h_dim_2
      (MorphismProperty.comp_mem (@AlgebraicGeometry.QuasiCompact.{u}) _ _ h_quasi_compact_18 h_quasi_compact_21)
      (le_trans h_dim_eq h_dim_2)

private theorem center_proper_subideal
    (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (approximation_bound_transfer : blowup_boundary_convergence.inductive_hypothesis_for_resolution hinv P A)
    (h_half_dim : blowup_boundary_convergence.boundary_condition_prop hinv P A)
    (S : torsion_data.{u}) (hS : blowup_boundary_convergence.valid_induction_hypothesis P S) :
    ∀ i < (blowup_boundary_convergence.apply_inverse_to_family hinv A S).toblowup_sequence.length,
      (blowup_boundary_convergence.apply_inverse_to_family hinv A S).toblowup_sequence.center i ≠ ⊤ := by
  obtain ⟨d, hpb, heq⟩ :=
    ideal_sheaf_smooth_resolution.blowup_boundary_convergence.existence_of_compatible_divisor approximation_bound_transfer h_half_dim ideal_sheaf_data_top_eq_top.{u}
      boundary_transfer_prop_smooth_base_change_3.{u} S hS
  rw [heq]
  exact hpb.center_ne_top_preserved_under_map
    (approximation_bound_transfer.boundary_centers_not_top _ (hS.ideal_sheaf_data_top_eq_top ideal_sheaf_data_top_eq_top.{u}))

theorem tower_comparison_with_multiplicity_bound
    (hinv : ideal_sheaf_data_compat_class.{u}) (n : ℕ) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (gauss_valuation_on_polynomials : ∀ j : ℕ, boundary_step_inductive_hypothesis (fun d => d ≤ n) j (A j) L)
    (T : torsion_data.{u}) (hV : T.good_hypotheses) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData)
    (hE : torsion_data.equivalent_non_top (T.base_change_along_field_ext K f).boundary E')
    (hV' : ((T.base_change_along_field_ext K f).set_boundary E').good_hypotheses)
    (hP' : ((T.base_change_along_field_ext K f).set_boundary E').dim ≤ n)
    (h_comap_bound : ∀ x : ↥((T.base_change_along_field_ext K f).set_boundary E').scheme,
      ideal_sheaf_order ((T.base_change_along_field_ext K f).set_boundary E').ideal x ≤ (T.mult : ℕ∞)) :
    stratification_lift (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base K f))
      (blowup_boundary_convergence.apply_inverse_to_family hinv A
        ((T.base_change_along_field_ext K f).set_boundary E')).toblowup_sequence
      (blowup_boundary_convergence.apply_inverse_to_family hinv A T).toblowup_sequence := by
  have hstrict := tower_comparison_via_field_extension hinv n A L gauss_valuation_on_polynomials T hV hP hO K f
    E' hE hV' hP'
  have h_nonzero_conductor : ((T.base_change_along_field_ext K f).set_boundary E').mult = T.mult := by
    rw [torsion_data.extend_mult_eq, torsion_data.base_change_mult_eq]
  have h_ideal_vanishes : ((T.base_change_along_field_ext K f).set_boundary E').ideal
      = T.ideal.comap (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base K f)) := by
    rw [torsion_data.extend_ideal_eq, torsion_data.base_change_ideal_eq]
  have h_extra_hypothesis_2 : ∀ x : ↥((T.base_change_along_field_ext K f).set_boundary E').scheme,
      ideal_sheaf_order ((T.base_change_along_field_ext K f).set_boundary E').ideal x
        ≤ ((((T.base_change_along_field_ext K f).set_boundary E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [h_nonzero_conductor]
    exact h_comap_bound x
  by_cases hemp : ideal_sheaf_smooth_resolution.ideal_sheaf_vanishing_set ((T.base_change_along_field_ext K f).set_boundary E').ideal
      ((T.base_change_along_field_ext K f).set_boundary E').mult = ∅
  · have hlen' : (blowup_boundary_convergence.apply_inverse_to_family hinv A
        ((T.base_change_along_field_ext K f).set_boundary E')).length = 0 :=
      ideal_sheaf_smooth_resolution.blowup_boundary_convergence.empty_vanishing_implies_zero_length hinv (fun d => d ≤ n) A
        ((T.base_change_along_field_ext K f).set_boundary E') hV' hP' h_extra_hypothesis_2 hemp
    have h_vanishing_set : ideal_sheaf_smooth_resolution.ideal_sheaf_vanishing_set
        (T.ideal.comap (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base K f))) T.mult = ∅ := by
      rw [h_ideal_vanishes, h_nonzero_conductor] at hemp
      exact hemp
    have : AlgebraicGeometry.Surjective (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base K f)) :=
      ideal_sheaf_smooth_resolution.fiber_pullback_ideal_sheaf.pullback_fst_surjective_fiber_pullback_ideal_sheaf T K f
    have vanishing_set_empty_3 : ideal_sheaf_smooth_resolution.ideal_sheaf_vanishing_set T.ideal T.mult = ∅ :=
      ideal_sheaf_smooth_resolution.comap_preserves_empty_vanishing_locus
        (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base K f)) T.ideal T.mult h_vanishing_set
    have hlen : (blowup_boundary_convergence.apply_inverse_to_family hinv A T).length = 0 :=
      ideal_sheaf_smooth_resolution.blowup_boundary_convergence.empty_vanishing_implies_zero_length hinv (fun d => d ≤ n) A T hV hP hO
        vanishing_set_empty_3
    exact ideal_sheaf_smooth_resolution.stratification_lift_empty_length _ _ _ hlen' hlen
  · have blowup_deriv_bound : blowup_boundary_convergence.valid_induction_hypothesis (fun d => d ≤ n)
        ((T.base_change_along_field_ext K f).set_boundary E') :=
      ⟨hP', h_extra_hypothesis_2, Set.nonempty_iff_ne_empty.mpr hemp, hV'⟩
    have hct := center_proper_subideal hinv (fun d => d ≤ n) A
      (bounded_degree_convergence hinv n A L gauss_valuation_on_polynomials) (main_refinement_property hinv (fun d => d ≤ n) A)
      ((T.base_change_along_field_ext K f).set_boundary E') blowup_deriv_bound
    exact (hstrict.weak_morphism_implies_morphism).lift_equiv_trans
      (ideal_sheaf_smooth_resolution.blowup_sequence.cover_refinement_exists _ hct)

private theorem closure_idempotent_smooth_base_change_3 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ideal_sheaf_smooth_resolution.torsion_data.filter_non_top (ideal_sheaf_smooth_resolution.torsion_data.filter_non_top L)
      = ideal_sheaf_smooth_resolution.torsion_data.filter_non_top L := by
  simp [ideal_sheaf_smooth_resolution.torsion_data.filter_non_top, List.filter_filter]

private theorem boundary_satisfies_refinement {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ideal_sheaf_smooth_resolution.torsion_data.equivalent_non_top (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.filter_non_top_ideals_blowup_boundary_convergence L) L := by
  rw [ideal_sheaf_smooth_resolution.torsion_data.equivalent_non_top_iff, normalize_list_eq]
  exact closure_idempotent_smooth_base_change_3 L

private theorem refinement_preserves_vanishing (S : ideal_sheaf_smooth_resolution.torsion_data.{u})
    (E F : List S.scheme.IdealSheafData)
    (hV : (S.set_boundary E).good_hypotheses)
    (hFE : ideal_sheaf_smooth_resolution.torsion_data.equivalent_non_top F E) :
    (S.set_boundary F).good_hypotheses := by
  have hEF : ideal_sheaf_smooth_resolution.torsion_data.equivalent_non_top E F := hFE.symm
  have h2 : ((S.set_boundary E).set_boundary F).good_hypotheses := by
    apply ideal_sheaf_smooth_resolution.torsion_data.trivial_instance_boundary_preservation <;> assumption
  exact h2

theorem tower_comparison_via_smooth_morphism
    (hinv : ideal_sheaf_data_compat_class.{u}) (n : ℕ) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (gauss_valuation_on_polynomials : ∀ j : ℕ, boundary_step_inductive_hypothesis (fun d => d ≤ n) j (A j) L)
    (hshift : concatenation_compatibility (fun d => d ≤ n) A)
    (T : torsion_data.{u}) (hV : T.good_hypotheses) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.stratum_inclusion = q)
    (E' : List Y.IdealSheafData)
    (hE : torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E')
    (hV' : ((T.pullback_structure Y q h).set_boundary E').good_hypotheses)
    (hP' : ((T.pullback_structure Y q h).set_boundary E').dim ≤ n)
    (h_comap_bound : ∀ x : ↥((T.pullback_structure Y q h).set_boundary E').scheme,
      ideal_sheaf_order ((T.pullback_structure Y q h).set_boundary E').ideal x ≤ (T.mult : ℕ∞)) :
    stratification_lift h
      (blowup_boundary_convergence.apply_inverse_to_family hinv A
        ((T.pullback_structure Y q h).set_boundary E')).toblowup_sequence
      (blowup_boundary_convergence.apply_inverse_to_family hinv A T).toblowup_sequence := by
  have hcz : CharZero T.base := by
    cases hV
    assumption
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth T.stratum_inclusion := by
    cases hV
    assumption
  have homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat h := inferInstance
  have ideal_comap_eq_5 : ((T.pullback_structure Y q h).set_boundary E').ideal = T.ideal.comap h :=
    (ideal_sheaf_smooth_resolution.torsion_data.extend_ideal_eq (T.pullback_structure Y q h) E').trans
      (ideal_sheaf_smooth_resolution.torsion_data.pullback_ideal_2 T Y q h)
  have h_pullback_mult : ((T.pullback_structure Y q h).set_boundary E').mult = T.mult :=
    (ideal_sheaf_smooth_resolution.torsion_data.extend_mult_eq (T.pullback_structure Y q h) E').trans
      (ideal_sheaf_smooth_resolution.torsion_data.pullback_multiplicity T Y q h)
  have h_formally_smooth_8 : ∀ x : ↥((T.pullback_structure Y q h).set_boundary E').scheme,
      ideal_sheaf_order ((T.pullback_structure Y q h).set_boundary E').ideal x
        ≤ ((((T.pullback_structure Y q h).set_boundary E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [h_pullback_mult]
    exact h_comap_bound x
  have h_homogeneous_in_set : ideal_sheaf_smooth_resolution.blowup_boundary_convergence.base_case_condition_blowup_boundary_convergence hinv (fun d => d ≤ n) A := by
    unfold ideal_sheaf_smooth_resolution.blowup_boundary_convergence.base_case_condition_blowup_boundary_convergence
    intros
    apply ideal_sheaf_smooth_resolution.blowup_boundary_convergence.smooth_tower_empty_fiber_result hinv
      (fun d => d ≤ n) A
    all_goals assumption
  by_cases hemp : ideal_sheaf_vanishing_set T.ideal T.mult = ∅
  · have h_sheaf_vanishing : ideal_sheaf_vanishing_set ((T.pullback_structure Y q h).set_boundary E').ideal
        ((T.pullback_structure Y q h).set_boundary E').mult = ∅ := by
      rw [ideal_comap_eq_5, h_pullback_mult]
      exact ideal_sheaf_smooth_resolution.blowup_boundary_convergence.smooth_comap_ideal_empty T hV h hemp
    refine ideal_sheaf_smooth_resolution.stratification_lift_empty_length h _ _ ?_ ?_
    · exact ideal_sheaf_smooth_resolution.blowup_boundary_convergence.empty_vanishing_implies_zero_length hinv (fun d => d ≤ n) A
        ((T.pullback_structure Y q h).set_boundary E') hV' hP' h_formally_smooth_8 h_sheaf_vanishing
    · exact ideal_sheaf_smooth_resolution.blowup_boundary_convergence.empty_vanishing_implies_zero_length hinv (fun d => d ≤ n) A
        T hV hP hO hemp
  · have kernel_nonzero : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hyp : ideal_sheaf_smooth_resolution.blowup_boundary_convergence.valid_induction_hypothesis (fun d => d ≤ n) T := ⟨hP, hO, kernel_nonzero, hV⟩
    by_cases h_sheaf_vanishing : ideal_sheaf_vanishing_set (T.ideal.comap h) T.mult = ∅
    · have ideal_sheaf_vanishing_2 : ideal_sheaf_vanishing_set ((T.pullback_structure Y q h).set_boundary E').ideal
          ((T.pullback_structure Y q h).set_boundary E').mult = ∅ := by
        rw [ideal_comap_eq_5, h_pullback_mult]
        exact h_sheaf_vanishing
      have hz : (blowup_boundary_convergence.apply_inverse_to_family hinv A
          ((T.pullback_structure Y q h).set_boundary E')).length = 0 :=
        ideal_sheaf_smooth_resolution.blowup_boundary_convergence.empty_vanishing_implies_zero_length hinv (fun d => d ≤ n) A
          ((T.pullback_structure Y q h).set_boundary E') hV' hP' h_formally_smooth_8 ideal_sheaf_vanishing_2
      exact ideal_sheaf_smooth_resolution.blowup_boundary_convergence.smooth_tower_empty_fiber_result hinv
        (fun d => d ≤ n) A T hyp Y h
        (blowup_boundary_convergence.apply_inverse_to_family hinv A
          ((T.pullback_structure Y q h).set_boundary E')).toblowup_sequence hz h_sheaf_vanishing
    · have ideal_sheaf_boundary : (ideal_sheaf_vanishing_set ((T.pullback_structure Y q h).set_boundary E').ideal
          ((T.pullback_structure Y q h).set_boundary E').mult).Nonempty := by
        rw [ideal_comap_eq_5, h_pullback_mult]
        exact Set.nonempty_iff_ne_empty.mpr h_sheaf_vanishing
      have quadratic_form_bounds_3 : ideal_sheaf_smooth_resolution.blowup_boundary_convergence.valid_induction_hypothesis (fun d => d ≤ n)
          ((T.pullback_structure Y q h).set_boundary E') := ⟨hP', h_formally_smooth_8, ideal_sheaf_boundary, hV'⟩
      have good_hypotheses_13 : (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T).good_hypotheses := ideal_sheaf_data_top_eq_top.{u} T hV
      have good_hypotheses_10 : (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.blowup_with_extra_ideals T q h E').good_hypotheses := by
        unfold ideal_sheaf_smooth_resolution.blowup_boundary_convergence.blowup_with_extra_ideals
        exact refinement_preserves_vanishing (T.pullback_structure Y q h) E'
          (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.filter_non_top_ideals_blowup_boundary_convergence E') hV' (boundary_satisfies_refinement E')
      have valuation_bound_10 : ideal_sheaf_smooth_resolution.blowup_boundary_convergence.valid_induction_hypothesis (fun d => d ≤ n)
          (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.blowup_with_extra_ideals T q h E') :=
        ⟨hP', h_formally_smooth_8, ideal_sheaf_boundary, good_hypotheses_10⟩
      have blowup_valuation_bounds : ideal_sheaf_smooth_resolution.blowup_boundary_convergence.valid_induction_hypothesis (fun d => d ≤ n)
          (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) := hyp.ideal_sheaf_data_top_eq_top ideal_sheaf_data_top_eq_top.{u}
      have h_proportionality : (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_chart_object
          (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13).good_hypotheses :=
        ideal_sheaf_smooth_resolution.stratification_ideal_multiplicity.restricted_stratum_nonempty auxiliary_bound_property_smooth_base_change_3 (fun d => d ≤ n) _ blowup_valuation_bounds
      have h_matrix_identity : (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_chart_object
          (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.blowup_with_extra_ideals T q h E') good_hypotheses_10).good_hypotheses :=
        ideal_sheaf_smooth_resolution.stratification_ideal_multiplicity.restricted_stratum_nonempty auxiliary_bound_property_smooth_base_change_3 (fun d => d ≤ n) _ valuation_bound_10
      have cost_bound_scaled : AlgebraicGeometry.IsNoetherian
          (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_chart_object
            (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13).scheme := h_proportionality.noetherian_scheme_from_condition
      have h_remaining_assumption : AlgebraicGeometry.IsNoetherian
          (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_chart_object
            (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.blowup_with_extra_ideals T q h E') good_hypotheses_10).scheme :=
        h_matrix_identity.noetherian_scheme_from_condition
      have h_noetherian_5 : AlgebraicGeometry.IsNoetherian
          (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.construct_derivative_bound
            (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.blowup_with_extra_ideals T q h E') good_hypotheses_10).sum_phi :=
        h_matrix_identity.noetherian_scheme_from_condition
      have h_locally_noetherian_7 : AlgebraicGeometry.IsLocallyNoetherian
          (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.construct_derivative_bound
            (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.blowup_with_extra_ideals T q h E') good_hypotheses_10).sum_phi :=
        inferInstance
      have h_quasi_compact_8 : AlgebraicGeometry.QuasiCompact
          (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_chart_object
            (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13).stratum_inclusion := by
        constructor
        intro U hU threshold_bound_indexing_construction
        have hns : TopologicalSpace.NoetherianSpace
            ↥(ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_chart_object
              (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13).scheme := inferInstance
        exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
      have quasi_compact_inst_2 : AlgebraicGeometry.QuasiCompact
          (CategoryTheory.CategoryStruct.comp
            (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_transition_morphism
              (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.blowup_with_extra_ideals T q h E') good_hypotheses_10) h) := by
        constructor
        intro U hU threshold_bound_indexing_construction
        have hns : TopologicalSpace.NoetherianSpace
            ↥(ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_chart_object
              (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.blowup_with_extra_ideals T q h E') good_hypotheses_10).scheme :=
          inferInstance
        exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
      have h_quasi_compact_18 : AlgebraicGeometry.QuasiCompact
          (CategoryTheory.Limits.pullback.snd
            (CategoryTheory.CategoryStruct.comp
              (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_transition_morphism
                (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.blowup_with_extra_ideals T q h E') good_hypotheses_10) h)
            (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_transition_morphism (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13)) :=
        pullback_snd_stable_under_base_change_smooth_base_change_3 (P := @AlgebraicGeometry.QuasiCompact.{u}) _ _
          quasi_compact_inst_2
      have etale_property : AlgebraicGeometry.Etale
          (CategoryTheory.Limits.pullback.fst
            (CategoryTheory.CategoryStruct.comp
              (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_transition_morphism
                (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.blowup_with_extra_ideals T q h E') good_hypotheses_10) h)
            (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_transition_morphism (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13)) :=
        pullback_fst_stable_under_base_change_smooth_base_change_3 (P := @AlgebraicGeometry.Etale.{u}) _ _
          (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_transition_etale (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13)
      have h_dim_eq := ideal_sheaf_smooth_resolution.etale_dim_le_of_finite_dim
        (CategoryTheory.Limits.pullback.fst
          (CategoryTheory.CategoryStruct.comp
            (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_transition_morphism
              (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.blowup_with_extra_ideals T q h E') good_hypotheses_10) h)
          (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_transition_morphism (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13))
        h_matrix_identity.scheme_krull_dim_lt_top
      have h_dim_bound_2 : (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.blowup_with_extra_ideals T q h E').dim
          = (T.pullback_structure Y q h).dim := rfl
      have h_dim : ideal_sheaf_smooth_resolution.scheme_dim
          (CategoryTheory.Limits.pullback
            (CategoryTheory.CategoryStruct.comp
              (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_transition_morphism
                (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.blowup_with_extra_ideals T q h E') good_hypotheses_10) h)
            (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_transition_morphism (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T) good_hypotheses_13))
          ≤ (T.pullback_structure Y q h).dim := by
        refine le_trans h_dim_eq ?_
        refine le_trans (ideal_sheaf_smooth_resolution.open_cover_pullback.restricted_scheme_dim_le_total _ good_hypotheses_10) ?_
        exact le_of_eq h_dim_bound_2
      exact ideal_sheaf_smooth_resolution.blowup_boundary_convergence.smooth_flat_pullback_relation
        hinv (fun d => d ≤ n) (fun _ _ hab hb => le_trans hab hb) A L gauss_valuation_on_polynomials hshift
        auxiliary_bound_property_smooth_base_change_3 auxiliary_global_property (ideal_sheaf_convergence_under_hypotheses all_hypotheses_bundle_alias.{u})
        local_covering_condition_preserved_under_smooth_pullback.{u} (main_existence_result_smooth_base_change_3 hinv (fun d => d ≤ n) A) h_homogeneous_in_set
        (bounded_degree_convergence hinv n A L gauss_valuation_on_polynomials) (main_refinement_property hinv (fun d => d ≤ n) A)
        (private_predicate_property (fun d => d ≤ n)) ideal_sheaf_data_top_eq_top.{u} boundary_transfer_prop_smooth_base_change_3.{u}
        T hV hP hO q h hq E' hE hV' hP' good_hypotheses_13 good_hypotheses_10
        (MorphismProperty.comp_mem (@AlgebraicGeometry.QuasiCompact.{u}) _ _ h_quasi_compact_18 h_quasi_compact_8)
        h_dim

theorem approx_sequence_converges (hinv : ideal_sheaf_data_compat_class.{u}) (n : ℕ)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (gauss_valuation_on_polynomials : ∀ j : ℕ, boundary_step_inductive_hypothesis (fun d => d ≤ n) j (A j) L)
    (hshift : concatenation_compatibility (fun d => d ≤ n) A) :
    blowup_boundary_convergence.resolution_inductive_statement hinv (fun d => d ≤ n) A L := by
  have h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u} := auxiliary_bound_property_smooth_base_change_3
  have inductive_hyp_2 : blowup_boundary_convergence.inductive_hypothesis_for_resolution hinv (fun d => d ≤ n) A :=
    bounded_degree_convergence hinv n A L gauss_valuation_on_polynomials
  have h_half_dim : blowup_boundary_convergence.boundary_condition_prop hinv (fun d => d ≤ n) A :=
    main_refinement_property hinv (fun d => d ≤ n) A
  refine ⟨all_hypotheses_bundle_alias.{u}.smooth_boundary_compatibility_ideal_sheaf_smooth_resolution_3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro k finrank_pos_6 W' W p g hg hsurj N μ Mem Z h_analytic_at_7
    exact @ideal_sheaf_smooth_resolution.local_property_from_surjective (fun K inst => @ideal_sheaf_smooth_resolution.ideal_sheaf_open_immersion_over_field K inst)
      local_property_prop_smooth_base_change_3.{u} k finrank_pos_6 W W' p g hg hsurj N μ Mem Z h_analytic_at_7
  · intro T hV hP hO K hfK h_alg_map_in_e f E' hE hV' hP' h_comap_bound
    exact @tower_comparison_with_multiplicity_bound hinv n A L gauss_valuation_on_polynomials T hV hP hO K hfK h_alg_map_in_e f E'
      hE hV' hP' h_comap_bound
  · intro T hV hP hO K hfK h_alg_map_in_e f E' hE hV' hP' h_multiplicity_bound_3
    exact @tower_comparison_via_field_extension hinv n A L gauss_valuation_on_polynomials T hV hP hO K hfK h_alg_map_in_e f
      E' hE hV' hP'
  · intro T h fourier_transform_sum_b_identity D i hi
    exact ideal_sheaf_smooth_resolution.blowup_boundary_convergence.composition_preserves_property_blowup_boundary_convergence hinv A T h fourier_transform_sum_b_identity D i hi
  · intro T h fourier_transform_sum_b_identity hd
    exact ideal_sheaf_smooth_resolution.blowup_boundary_convergence.locally_noetherian_divisor_and_chain hinv A h_nonzero_points_sum T h fourier_transform_sum_b_identity hd
  · intro T h fourier_transform_sum_b_identity hd
    have frame_derivative_formula : T.good_hypotheses := h.valid
    have hcz : CharZero T.base := by
      cases frame_derivative_formula
      assumption
    have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth T.stratum_inclusion := by
      cases frame_derivative_formula
      assumption
    have h_intro_135 : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion := frame_derivative_formula.locally_finite_type_13
    have hsurj : AlgebraicGeometry.Surjective (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_transition_morphism T frame_derivative_formula) :=
      ideal_sheaf_smooth_resolution.blowup_boundary_convergence.valid_construction_is_surjective all_hypotheses_bundle_alias.{u} T h
    have open_immersion_iso : ideal_sheaf_smooth_resolution.blowup_boundary_convergence.pointwise_open_immersion
        (ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.atlas_transition_morphism T frame_derivative_formula) :=
      ideal_sheaf_smooth_resolution.open_cover_pullback.thickening_map_is_quasi_compact T frame_derivative_formula
    have h_nonzero_conductor : 1 ≤ ideal_sheaf_smooth_resolution.atlas_tower_lift_construction.multiplicity_index T := ideal_sheaf_smooth_resolution.mult_positive T.mult
    have h_pos_zero_two := ideal_sheaf_smooth_resolution.blowup_boundary_convergence.locally_noetherian_divisor_and_chain hinv A h_nonzero_points_sum T h fourier_transform_sum_b_identity hd
    exact ideal_sheaf_smooth_resolution.main_divisor_property hinv (fun d => d ≤ n) A T h open_immersion_iso h_nonzero_conductor fourier_transform_sum_b_identity hd h_pos_zero_two.1 h_pos_zero_two.2
      (fun D i hi =>
        ideal_sheaf_smooth_resolution.blowup_boundary_convergence.composition_preserves_property_blowup_boundary_convergence hinv A T h fourier_transform_sum_b_identity D i hi)
  · intro T hV fourier_transform_sum_b_identity I m hm
    exact boundary_condition_transfer T hV fourier_transform_sum_b_identity I m hm
  · intro T hV hO s i hi x
    exact ideal_sheaf_smooth_resolution.blowup_boundary_convergence.multiplicity_bound_on_components h_nonzero_points_sum T hV hO s i hi x
  · intro T hV hP hO Y q g smooth_lift hq E' hE hV' hP' h_comap_bound
    exact @tower_comparison_via_smooth_morphism hinv n A L gauss_valuation_on_polynomials hshift T hV hP hO Y q g smooth_lift
      hq E' hE hV' hP' h_comap_bound
  · intro T hV hP hO Y q g smooth_lift h_extra_15 hq E' hE hV' hP' h_comap_bound
    have hpb := @tower_comparison_via_smooth_morphism hinv n A L gauss_valuation_on_polynomials hshift T hV hP hO Y q g
      smooth_lift hq E' hE hV' hP' h_comap_bound
    refine @ideal_sheaf_smooth_resolution.stratification_lift.lift_implies_equivalence_under_surjective _ _ _ h_extra_15 _ _ hpb ?_
    intro i hi
    by_cases hemp : ideal_sheaf_smooth_resolution.ideal_sheaf_vanishing_set T.ideal T.mult = ∅
    · exfalso
      have hlen : (ideal_sheaf_smooth_resolution.blowup_boundary_convergence.apply_inverse_to_family hinv A T).toblowup_sequence.length = 0 :=
        ideal_sheaf_smooth_resolution.blowup_boundary_convergence.empty_vanishing_implies_zero_length hinv (fun d => d ≤ n) A T hV hP hO
          hemp
      omega
    · have kernel_nonzero : (ideal_sheaf_smooth_resolution.ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hemp
      have hyp : ideal_sheaf_smooth_resolution.blowup_boundary_convergence.valid_induction_hypothesis (fun d => d ≤ n) T := ⟨hP, hO, kernel_nonzero, hV⟩
      obtain ⟨one_then_delta, iterated_deriv_eq, heq⟩ :=
        ideal_sheaf_smooth_resolution.blowup_boundary_convergence.existence_of_compatible_divisor inductive_hyp_2 h_half_dim ideal_sheaf_data_top_eq_top.{u}
          boundary_transfer_prop_smooth_base_change_3.{u} T hyp
      rw [heq] at hi ⊢
      refine iterated_deriv_eq.center_ne_top_preserved_under_map ?_ i hi
      intro l hl
      exact inductive_hyp_2.boundary_centers_not_top (ideal_sheaf_smooth_resolution.divisor_cover_construction.remove_top_boundary T)
        (hyp.ideal_sheaf_data_top_eq_top ideal_sheaf_data_top_eq_top.{u}) l hl
  · intro T h
    exact ideal_sheaf_smooth_resolution.blowup_boundary_convergence.valid_construction_is_flat T h
  · intro T h
    exact ideal_sheaf_smooth_resolution.blowup_boundary_convergence.valid_construction_is_surjective all_hypotheses_bundle_alias.{u} T h
  · intro T hV Y q e explicit_5x5_matrix hq J left_kernel_of_one_minus_eps ε hε
    exact @ideal_sheaf_smooth_resolution.blowup_boundary_convergence.closed_immersion_substitution_dim_preserved T hV Y q e explicit_5x5_matrix hq J left_kernel_of_one_minus_eps ε hε
  · intro T frame_derivative_formula hm
    exact ideal_sheaf_smooth_resolution.blowup_boundary_convergence.unit_mult_ideal_eq_original T frame_derivative_formula hm
  · exact ideal_sheaf_data_top_eq_top.{u}
  · intro T hV h_t_2 Y q e explicit_5x5_matrix _hq hD
    exact @closed_immersion_preserves T hV Y e explicit_5x5_matrix hD

theorem approx_sequence_limit_unique (hinv : ideal_sheaf_data_compat_class.{u}) (n : ℕ)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (L L' : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (ideal_restriction_norm_bound : tower_induction_hypothesis (fun d => d < n) L L')
    (gauss_valuation_on_polynomials : ∀ j : ℕ, boundary_step_inductive_hypothesis (fun d => d ≤ n) j (A j) L)
    (hshift : concatenation_compatibility (fun d => d ≤ n) A) :
    full_inductive_property (fun d => d ≤ n) (blowup_boundary_convergence.apply_inverse_to_family hinv A) L :=
  ideal_sheaf_smooth_resolution.blowup_boundary_convergence.approx_sequence_limit_unique hinv n A L L' ideal_restriction_norm_bound gauss_valuation_on_polynomials
    (bounded_degree_convergence hinv n A L gauss_valuation_on_polynomials)
    (approx_sequence_converges hinv n A L gauss_valuation_on_polynomials hshift)

theorem approx_limit_via_residual
    (hres : existence_of_factorization_through_closed_immersion.{u}) :
    ∀ (n : ℕ) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (L L' : uniform_family_type_ideal_sheaf_smooth_resolution.{u}),
      tower_induction_hypothesis (fun d => d < n) L L' →
      (∀ j : ℕ, boundary_step_inductive_hypothesis (fun d => d ≤ n) j (A j) L) →
      concatenation_compatibility (fun d => d ≤ n) A →
      full_inductive_property (fun d => d ≤ n) ((build_resolution_data hres).borel_apply_family A) L := by
  intro n A L L' ideal_restriction_norm_bound gauss_valuation_on_polynomials hshift
  have h : full_inductive_property (fun d => d ≤ n)
      (blowup_boundary_convergence.apply_inverse_to_family ideal_sheaf_data_compat_instance.{u} A) L :=
    approx_sequence_limit_unique ideal_sheaf_data_compat_instance.{u} n A L L' ideal_restriction_norm_bound gauss_valuation_on_polynomials hshift
  have heq : (build_resolution_data hres).borel_apply_family A
      = blowup_boundary_convergence.apply_inverse_to_family ideal_sheaf_data_compat_instance.{u} A := by
    funext T
    rfl
  rw [heq]
  exact h

theorem approx_limit_via_residual_duplicate
    (hres : existence_of_factorization_through_closed_immersion.{u}) :
    ∀ (n : ℕ) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (L L' : uniform_family_type_ideal_sheaf_smooth_resolution.{u}),
      tower_induction_hypothesis (fun d => d < n) L L' →
      (∀ j : ℕ, boundary_step_inductive_hypothesis (fun d => d ≤ n) j (A j) L) →
      concatenation_compatibility (fun d => d ≤ n) A →
      full_inductive_property (fun d => d ≤ n) ((build_resolution_data hres).borel_apply_family A) L :=
  approx_limit_via_residual hres
