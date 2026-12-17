import Proofs.asymptotic_prop_conditions
import Proofs.dense_subring_extension

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

open probabilistic_independence_bounds low_filtration_decomposition conditional_lift_independence in
theorem condition_on_n_addition : prop_condition_on_n_addition_universally_quantified := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c lift_family_to N N' _ h_main_bound_2 hunif h_nu_in_lattice h_det_nonzero term_vqowkd h_second_component_10
  have hγ := ok.pf
  have hγ' : polynomial_function_family p (lam • indicator_one_on_support p - indicator_nnreal_module_map_teichmuller U) := (property_of_base_function.smul lam).sub_2 hγ.1.1
  have hj : o + 1 ≤ m + 1 := ho
  set V := theta_specialization ι (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o)
  set E := theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)
  set I₀ := image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (o + 1)) ι {0}
  set I₁ := image_finset_under_embedding_independent_family_triangular_decomposition (p ^ (m + 1)) ι {1}
  have hd : Disjoint I₀ I₁ := by
    rw [Finset.disjoint_left]
    intro a h₁ h₂
    simp only [I₀, I₁, Finset.image_singleton, Finset.mem_singleton] at h₁ h₂
    rw [h₁, trace_JAJA, trace_JAJA] at h₂
    exact absurd (ι.injective (Prod.ext_iff.1 h₂).2) (by decide)
  have formal_derivative_lift : DependsOn V (I₀ : Set pair_index_type_entropy_decomposition_determinant) := depends_on_support_subset ι Finsupp.support_single_subset
  have lifted_point_value : DependsOn E (I₁ : Set pair_index_type_entropy_decomposition_determinant) := depends_on_support_subset ι Finsupp.support_single_subset
  have hV : proper_analytic_action_data V := teichmuller_nat_is_unit 0
  have hE : proper_analytic_action_data E := teichmuller_nat_is_unit 1
  have h_indep_4 : Indep V E := indep_of_disjoint_index_sets formal_derivative_lift lifted_point_value hd
  have lmap_domain_finsupp : N'.up = S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) V := by
    rw [term_vqowkd, S.fg_case_simplifies (Submodule.fg_span_singleton _), ← succ_eq_span_singleton_module_map_teichmuller_3,
      S.constructed_object_at_coordinate_equals_G hγ (show is_initial_value (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p o) from basis_vector_is_unit 1 0) le_rfl]
  have degree_shift_add_monoid_hom : N.up = S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) E := by
    rw [h_nu_in_lattice, S.fg_case_simplifies (Submodule.fg_span_singleton _), ← succ_eq_span_singleton_module_map_teichmuller_3,
      S.constructed_object_at_coordinate_equals_G hγ (show is_initial_value (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m) from basis_vector_is_unit 1 1) le_rfl]
  have h_eval_eq_11 : N'.bounded_of_succ = S.co (indicator_nnreal_module_map_teichmuller U) lam (o + 1) V ⊞₂ lam • indexed_module_construction W I₀ :=
    h_second_component_10.trans (main_result_dense_subring_extension_property p W Dg S U lam o ι 0 hU hI ok).1
  have h_eval_eq_12 : N.bounded_of_succ = S.co (indicator_nnreal_module_map_teichmuller U) lam (m + 1) E ⊞₂ lam • indexed_module_construction W I₁ :=
    h_det_nonzero.trans (main_result_dense_subring_extension_property p W Dg S U lam m ι 1 hU hI ok).1
  have base_exp_two_b_pow_b := co_output_in_cone S hγ hV lam
  have c_i_in_E := co_output_in_cone S hγ hE lam
  have g_in_v := g_output_in_cone S hγ hV
  have mem_pow_mul_E := g_output_in_cone S hγ hE
  have bounded_of_succ : N'.bounded_of_succ ⊞₂ N.bounded_of_succ =
      (S.co (indicator_nnreal_module_map_teichmuller U) lam (o + 1) V ⊞₂ S.co (indicator_nnreal_module_map_teichmuller U) lam (m + 1) E) ⊞₂ lam • indexed_module_construction W (I₀ ∪ I₁) := by
    rw [h_eval_eq_11, h_eval_eq_12, coordinate_projection_support.rounding_additive_split hd (base_exp_two_b_pow_b.2.indep_implies_determined formal_derivative_lift) (c_i_in_E.2.indep_implies_determined lifted_point_value)]
  have top : (S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) V ⊞₂ S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) E) ⊞₂
      (S.co (indicator_nnreal_module_map_teichmuller U) lam (o + 1) V ⊞₂ S.co (indicator_nnreal_module_map_teichmuller U) lam (m + 1) E) = lam • gamma_condition W (coordinate_projection_probabilistic_independence_bounds (I₀ ∪ I₁)) := by
    have co_dominates_g_result := g_set_le_co_set S hγ ok.le hV
    rw [(pythagorean_indep_families h_indep_4 g_in_v.1 base_exp_two_b_pow_b.1 co_dominates_g_result.box g_in_v.2 base_exp_two_b_pow_b.2 mem_pow_mul_E.2 c_i_in_E.2).2.2, S.g_plus_co_equals_scaled_W hγ ok.le hV,
      S.g_plus_co_equals_scaled_W hγ ok.le hE, ← box_equivariant, height_v_d_eq_height_singleton, height_v_d_eq_height_singleton, ← W_union_decomposition hd]
  have h_pow_le_e : proper_analytic_action_data (pair_height_add lift_family_to E) := by
    have e : bool_indexed_family_zmod lift_family_to E 0 false = lift_family_to := funext fun ω => by simp [bool_indexed_family_zmod]
    have := conditional_lift_independence.equidistributed_pair_iff hunif (a := false) (b := true) (by decide)
    rwa [e] at this
  set κ : ZMod (p ^ (m + 1)) := (p : ZMod (p ^ (m + 1))) ^ c
  set Y : saturation_set → ZMod (p ^ (m + 1)) := fun ω => lift_family_to ω + κ * E ω
  set transfer_map_def : saturation_set → ZMod (p ^ (o + 1)) := fun ω => truncated_composition_in_kernel p (o + 1) (Y ω)
  have hYE : proper_analytic_action_data (pair_height_add Y E) := cone_pairing_decomposition.independence_add_scalar_multiple h_pow_le_e κ
  have hY : proper_analytic_action_data Y := (indep_pair_iff_probabilistic_independence_bounds_3.1 hYE).1
  have y_in_orbit : proper_analytic_action_data transfer_map_def := lift_reduction_interpolation.zmod_reduction_preserves_property hj hY
  have split : ∀ ω, transfer_map_def ω = V ω + truncated_composition_in_kernel p (o + 1) κ * truncated_composition_in_kernel p (o + 1) (E ω) := fun ω => by
    simp only [transfer_map_def, Y]
    rw [reduction_additive hj, residue_map_multiplicative_valuation_subring_residue_4 hj, ← congrFun h_main_bound_2 ω]
  have indep_pair_3 : Indep transfer_map_def E :=
    (indep_pair_iff_probabilistic_independence_bounds_3.1 hYE).2.2.mono (fun ω ω' e => congrArg (truncated_composition_in_kernel p (o + 1)) e) fun _ _ e => e
  have h_eq_indicator : S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) transfer_map_def = S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (o + 1) Y := by
    rw [S.G_diag_equals_Z]
    rfl
  have low : ∀ γ, S.G γ (m + 1) (o + 1) lift_family_to = S.G γ (o + 1) (o + 1) V := fun γ => by
    rw [← S.G_up_compatibility le_rfl hj]
    exact congrArg _ h_main_bound_2
  have apply_equiv_x : ∀ γ, polynomial_function_family p γ → S.G γ (o + 1) (o + 1) V ⊞₂ S.G γ (m + 1) (m + 1) E =
      S.G γ (m + 1) (o + 1) Y ⊞₂ S.G γ (m + 1) (m + 1) E := fun γ bdd_above_cond => by
    have sh := S.gauss_lemma_divisibility_general bdd_above_cond hj le_rfl (by omega : o + 1 ≤ m + 1 + c) 1 lift_family_to E h_pow_le_e
    simp only [mul_one] at sh
    rw [← low γ]
    exact sh.symm
  have h_forall_3 : ∀ n (Z : saturation_set → ZMod (p ^ n)),
      S.co (indicator_nnreal_module_map_teichmuller U) lam n Z = S.G (lam • indicator_one_on_support p - indicator_nnreal_module_map_teichmuller U) n n Z ⊞₂ lam • def_complement_element Dg n Z := fun n Z => by
    rw [S.G_diag_equals_Z]
    rfl
  have radius_volume_bound : is_nonpositive_on_special_set (lam • def_complement_element Dg (o + 1) V) ∧ stabilizer_of_coloring V (lam • def_complement_element Dg (o + 1) V) :=
    ⟨((zeta_measure_structure.diagonal_is_valid_measure (D := Dg) _).valid_implies_well_formed _ hV).smul lam, (fixed_set_of_cocycle_nonempty_closed _).1.smul lam _ ((zeta_measure_structure.diagonal_is_valid_measure (D := Dg) _).eqv.span_implies hV)⟩
  have exp_quadratic_approx : is_nonpositive_on_special_set (lam • def_complement_element Dg (m + 1) E) ∧ stabilizer_of_coloring E (lam • def_complement_element Dg (m + 1) E) :=
    ⟨((zeta_measure_structure.diagonal_is_valid_measure (D := Dg) _).valid_implies_well_formed _ hE).smul lam, (fixed_set_of_cocycle_nonempty_closed _).1.smul lam _ ((zeta_measure_structure.diagonal_is_valid_measure (D := Dg) _).eqv.span_implies hE)⟩
  have g_in_cone_result := g_output_in_cone S hγ' hV
  have h_g_in_cone := g_output_in_cone S hγ' hE
  have butterfly_exchange_law : S.co (indicator_nnreal_module_map_teichmuller U) lam (o + 1) V ⊞₂ S.co (indicator_nnreal_module_map_teichmuller U) lam (m + 1) E =
      (S.G (lam • indicator_one_on_support p - indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) V ⊞₂ S.G (lam • indicator_one_on_support p - indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) E) ⊞₂
        (lam • def_complement_element Dg (o + 1) V ⊞₂ lam • def_complement_element Dg (m + 1) E) := by
    rw [h_forall_3, h_forall_3, (pythagorean_indep_families h_indep_4 g_in_cone_result.1 radius_volume_bound.1 (h_forall_3 _ V ▸ base_exp_two_b_pow_b.1) g_in_cone_result.2 radius_volume_bound.2 h_g_in_cone.2 exp_quadratic_approx.2).2.2]
  have h_subset_union : (I₀ : Set pair_index_type_entropy_decomposition_determinant) ⊆ (I₀ ∪ I₁ : Finset pair_index_type_entropy_decomposition_determinant) := Finset.coe_subset.2 Finset.subset_union_left
  have i1_subset_union : (I₁ : Set pair_index_type_entropy_decomposition_determinant) ⊆ (I₀ ∪ I₁ : Finset pair_index_type_entropy_decomposition_determinant) := Finset.coe_subset.2 Finset.subset_union_right
  have hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I₀ ∪ I₁) (S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) V ⊞₂ S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) E) :=
    (indexed_fixed_set_nonempty_closed _).1.box _ (g_in_v.2.indep_implies_determined (formal_derivative_lift.mono h_subset_union)) _ (mem_pow_mul_E.2.indep_implies_determined (lifted_point_value.mono i1_subset_union))
  have hxc : is_nonpositive_on_special_set (S.co (indicator_nnreal_module_map_teichmuller U) lam (o + 1) V ⊞₂ S.co (indicator_nnreal_module_map_teichmuller U) lam (m + 1) E) ∧
      renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I₀ ∪ I₁) (S.co (indicator_nnreal_module_map_teichmuller U) lam (o + 1) V ⊞₂ S.co (indicator_nnreal_module_map_teichmuller U) lam (m + 1) E) :=
    ⟨product_mmf_pairing.sum_of_eqv_elements_is_eqv (S.co_is_convolution hγ lam (o + 1)) (S.co_is_convolution hγ lam (m + 1)) (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hV, hE, h_indep_4⟩),
      (indexed_fixed_set_nonempty_closed _).1.box _ (base_exp_two_b_pow_b.2.indep_implies_determined (formal_derivative_lift.mono h_subset_union)) _ (c_i_in_E.2.indep_implies_determined (lifted_point_value.mono i1_subset_union))⟩
  obtain ⟨-, -, -, transitive_via⟩ := decomposition_with_cone_membership (B := partition_block.image_finset_under_embedding_dense_module_evaluation (I₀ ∪ I₁)) ⟨hxc.1, membership_iff_characterization.2 hxc.2⟩ (membership_iff_characterization.2 hx)
    (by rw [top_of_construction_eq]; exact top)
  rw [lmap_domain_finsupp, degree_shift_add_monoid_hom, bounded_of_succ, ← bottom_of_construction_eq]
  have g_in_cone_snd := (g_output_in_cone S hγ y_in_orbit).2
  refine transitive_via _ (membership_iff_characterization.2 (g_in_cone_snd.indep_implies_determined fun ω ω' h => ?_)) ?_
  · rw [split, split, formal_derivative_lift fun n hn => h n (h_subset_union hn), lifted_point_value fun n hn => h n (i1_subset_union hn)]
  have mass : normed_smul_metric_space.fin_sum_inclusion (S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) transfer_map_def) (gamma_condition W (coordinate_projection_probabilistic_independence_bounds (I₀ ∪ I₁))) =
      ((o + 1 : ℕ) : ℝ) * integral_single p (indicator_nnreal_module_map_teichmuller U) := by
    have eval_at_point_derivation_wronskian_galois_invariance : gamma_condition W V = gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀) := height_v_d_eq_height_singleton 0
    have exponential_bound_k_bounded_field_degree_framework : gamma_condition W E = gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₁) := height_v_d_eq_height_singleton 1
    have e : gamma_condition W (coordinate_projection_probabilistic_independence_bounds (I₀ ∪ I₁)) = gamma_condition W (pair_height_add transfer_map_def E) := by
      rw [W_union_decomposition hd, ← eval_at_point_derivation_wronskian_galois_invariance, ← exponential_bound_k_bounded_field_degree_framework, ← (indep_pair_map_add_and_orthogonal h_indep_4).1]
      refine W_eq_of_mutual_equiv (fun ω ω' e => ?_) (fun ω ω' e => ?_)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        have h₁ := split ω
        have h₂ := split ω'
        rw [show transfer_map_def ω = transfer_map_def ω' from e₁, show E ω = E ω' from e₂] at h₁
        exact add_right_cancel (h₁.symm.trans h₂)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        show transfer_map_def ω = transfer_map_def ω'
        rw [split, split, show V ω = V ω' from e₁, show E ω = E ω' from e₂]
    rw [e, (indep_conditional_expectation_orthogonality indep_pair_3 g_in_cone_snd).1, hermitian_trace_form_symmetric, S.inner_product_top_with_g_formula hγ le_rfl y_in_orbit]
  rw [top_of_construction_eq, mass, h_eq_indicator, apply_equiv_x _ hγ, butterfly_exchange_law, apply_equiv_x _ hγ']
  have pos : ∀ u, exists_coloring_stabilizer_probabilistic_independence_bounds_3 u → 0 ≤ normed_smul_metric_space.fin_sum_inclusion (S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (o + 1) Y) u := fun u hu =>
    nonneg_pairing_probabilistic_independence_bounds_3 (S.G_satisfies_property hγ hj) (S.G_monotone_in_A hγ hγ le_rfl le_rfl hj) hY hu
  have n₁ := pos _ ⟨I₁, mem_pow_mul_E.2.mono (depends_on_implies_membership lifted_point_value)⟩
  have n₂ := pos _ ⟨I₁, h_g_in_cone.2.mono (depends_on_implies_membership lifted_point_value)⟩
  have n₃ := pos _ ⟨I₀ ∪ I₁, (fixed_set_of_cocycle_nonempty_closed _).1.box _ (radius_volume_bound.2.mono (depends_on_implies_membership (formal_derivative_lift.mono h_subset_union))) _
    (exp_quadratic_approx.2.mono (depends_on_implies_membership (lifted_point_value.mono i1_subset_union)))⟩
  have b₁ := additive_pairing (S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (o + 1) Y) (S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (o + 1) Y)
    (S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) E)
  have b₂ := additive_pairing (S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (o + 1) Y)
    (S.G (lam • indicator_one_on_support p - indicator_nnreal_module_map_teichmuller U) (m + 1) (o + 1) Y ⊞₂ S.G (lam • indicator_one_on_support p - indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) E)
    (lam • def_complement_element Dg (o + 1) V ⊞₂ lam • def_complement_element Dg (m + 1) E)
  have b₃ := additive_pairing (S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (o + 1) Y) (S.G (lam • indicator_one_on_support p - indicator_nnreal_module_map_teichmuller U) (m + 1) (o + 1) Y)
    (S.G (lam • indicator_one_on_support p - indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) E)
  have g₁ := S.gram (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) (m + 1) (o + 1) (o + 1) Y hγ hγ hj hj hY
  have g₂ := S.gram (indicator_nnreal_module_map_teichmuller U) (lam • indicator_one_on_support p - indicator_nnreal_module_map_teichmuller U) (m + 1) (o + 1) (o + 1) Y hγ hγ' hj hj hY
  rw [min_self] at g₁ g₂
  have key : (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * integral_single p (indicator_nnreal_module_map_teichmuller U)) =
      ((o + 1 : ℕ) : ℝ) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) + ((o + 1 : ℕ) : ℝ) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (lam • indicator_one_on_support p - indicator_nnreal_module_map_teichmuller U) := by
    rw [← mul_add, weight_addition_identity_low_filtration_decomposition_3 hγ ok.le]
    ring
  change (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * integral_single p (indicator_nnreal_module_map_teichmuller U)) ≤ _
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
