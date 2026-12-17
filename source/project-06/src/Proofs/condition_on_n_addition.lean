import Proofs.asymptotic_prop_conditions
import Proofs.dense_subring_extension

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

open probabilistic_independence_bounds low_filtration_decomposition conditional_lift_independence in
theorem condition_on_n_addition : prop_condition_on_n_addition_universally_quantified := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c lift_family_to N N' _ h_main_bound_3 hunif h_nu_in_lattice h_det_nonzero term_dtouxi h_second_component_6
  have hγ := ok.pf
  have hγ' : approximation_transfer_3 p (lam • indicator_one_on_support p - indicator_nnreal_module_map_teichmuller U) := (integrable_indicator_one.smul lam).sub_2 hγ.1.1
  have hj : o + 1 ≤ m + 1 := ho
  set V := teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o)
  set E := teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m)
  set I₀ := mapped_finset_image (p ^ (o + 1)) ι {0}
  set I₁ := mapped_finset_image (p ^ (m + 1)) ι {1}
  have hd : Disjoint I₀ I₁ := by
    rw [Finset.disjoint_left]
    intro a h₁ h₂
    simp only [I₀, I₁, Finset.image_singleton, Finset.mem_singleton] at h₁ h₂
    rw [h₁, index_shift_fn, index_shift_fn] at h₂
    exact absurd (ι.injective (Prod.ext_iff.1 h₂).2) (by decide)
  have formal_derivative_lift : DependsOn V (I₀ : Set pair_index_type_entropy_decomposition_determinant) := depends_on_mapped_support ι Finsupp.support_single_subset
  have lifted_point_value : DependsOn E (I₁ : Set pair_index_type_entropy_decomposition_determinant) := depends_on_mapped_support ι Finsupp.support_single_subset
  have hV : uniform_random_variable V := zmod_nat_indep 0
  have hE : uniform_random_variable E := zmod_nat_indep 1
  have h_indep : Indep V E := indep_of_disjoint_supports_probabilistic_independence_bounds formal_derivative_lift lifted_point_value hd
  have lmap_domain_finsupp : N'.up = S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) V := by
    rw [term_dtouxi, S.fg_s_implies_s_eq (Submodule.fg_span_singleton _), ← succ_eq_span_singleton_module_map_teichmuller_2,
      S.lift_of_component hγ (show is_initial_value (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p o) from unnamed_module_map_teichmuller 1 0) le_rfl]
  have degree_shift_add_monoid_hom : N.up = S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) E := by
    rw [h_nu_in_lattice, S.fg_s_implies_s_eq (Submodule.fg_span_singleton _), ← succ_eq_span_singleton_module_map_teichmuller_2,
      S.lift_of_component hγ (show is_initial_value (single_finsupp_probabilistic_independence_bounds 1 : finsupp_zmod_p_pow p m) from unnamed_module_map_teichmuller 1 1) le_rfl]
  have h_eval_eq_6 : N'.eval_composed_with_w_nonzero = S.co (indicator_nnreal_module_map_teichmuller U) lam (o + 1) V ⊞₂ lam • indexed_module_construction W I₀ :=
    h_second_component_6.trans (main_result_dense_subring_extension_property p W Dg S U lam o ι 0 hU hI ok).1
  have h_eval_eq_7 : N.eval_composed_with_w_nonzero = S.co (indicator_nnreal_module_map_teichmuller U) lam (m + 1) E ⊞₂ lam • indexed_module_construction W I₁ :=
    h_det_nonzero.trans (main_result_dense_subring_extension_property p W Dg S U lam m ι 1 hU hI ok).1
  have base_exp_two_b_pow_b := co_in_cone S hγ hV lam
  have pi_form_sum := co_in_cone S hγ hE lam
  have g_in_v := g_in_cone S hγ hV
  have next_n_formula := g_in_cone S hγ hE
  have eval_composed_with_w_nonzero : N'.eval_composed_with_w_nonzero ⊞₂ N.eval_composed_with_w_nonzero =
      (S.co (indicator_nnreal_module_map_teichmuller U) lam (o + 1) V ⊞₂ S.co (indicator_nnreal_module_map_teichmuller U) lam (m + 1) E) ⊞₂ lam • indexed_module_construction W (I₀ ∪ I₁) := by
    rw [h_eval_eq_6, h_eval_eq_7, coordinate_projection_support.distribute_addition_over_construction hd (base_exp_two_b_pow_b.2.atom_in_empty_support formal_derivative_lift) (pi_form_sum.2.atom_in_empty_support lifted_point_value)]
  have top : (S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) V ⊞₂ S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) E) ⊞₂
      (S.co (indicator_nnreal_module_map_teichmuller U) lam (o + 1) V ⊞₂ S.co (indicator_nnreal_module_map_teichmuller U) lam (m + 1) E) = lam • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (I₀ ∪ I₁)) := by
    have co_dominates_g_result := co_dominates_g S hγ ok.le hV
    rw [(pythagorean_independent_families h_indep g_in_v.1 base_exp_two_b_pow_b.1 co_dominates_g_result.box g_in_v.2 base_exp_two_b_pow_b.2 next_n_formula.2 pi_form_sum.2).2.2, S.g_top_plus_co_eq_scaled_W hγ ok.le hV,
      S.g_top_plus_co_eq_scaled_W hγ ok.le hE, ← smul_sup_2, dim_v_d_eq_dim_complement, dim_v_d_eq_dim_complement, ← measure_additive_disjoint hd]
  have h_pow_le_e : uniform_random_variable (shifted_pair lift_family_to E) := by
    have e : bool_indexed_family_zmod lift_family_to E 0 false = lift_family_to := funext fun ω => by simp [bool_indexed_family_zmod]
    have := conditional_lift_independence.pair_independent hunif (a := false) (b := true) (by decide)
    rwa [e] at this
  set κ : ZMod (p ^ (m + 1)) := (p : ZMod (p ^ (m + 1))) ^ c
  set Y : product_finite_type → ZMod (p ^ (m + 1)) := fun ω => lift_family_to ω + κ * E ω
  set transfer_map_def : product_finite_type → ZMod (p ^ (o + 1)) := fun ω => subgroup_map p (o + 1) (Y ω)
  have hYE : uniform_random_variable (shifted_pair Y E) := cone_pairing_decomposition.independent_add_multiple h_pow_le_e κ
  have hY : uniform_random_variable Y := (indep_pair_iff_probabilistic_independence_bounds_2.1 hYE).1
  have y_in_orbit : uniform_random_variable transfer_map_def := lift_reduction_interpolation.exponential_sum_preserved_under_reduction hj hY
  have split : ∀ ω, transfer_map_def ω = V ω + subgroup_map p (o + 1) κ * subgroup_map p (o + 1) (E ω) := fun ω => by
    simp only [transfer_map_def, Y]
    rw [cast_zmod_add hj, cast_zmod_mul hj, ← congrFun h_main_bound_3 ω]
  have indep_pair : Indep transfer_map_def E :=
    (indep_pair_iff_probabilistic_independence_bounds_2.1 hYE).2.2.mono (fun ω ω' e => congrArg (subgroup_map p (o + 1)) e) fun _ _ e => e
  have h_eq_indicator : S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) transfer_map_def = S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (o + 1) Y := by
    rw [S.S_G_at_top_equals_S_Z]
    rfl
  have low : ∀ γ, S.G γ (m + 1) (o + 1) lift_family_to = S.G γ (o + 1) (o + 1) V := fun γ => by
    rw [← S.S_G_up_compatibility le_rfl hj]
    exact congrArg _ h_main_bound_3
  have shear_map : ∀ γ, approximation_transfer_3 p γ → S.G γ (o + 1) (o + 1) V ⊞₂ S.G γ (m + 1) (m + 1) E =
      S.G γ (m + 1) (o + 1) Y ⊞₂ S.G γ (m + 1) (m + 1) E := fun γ bdd_above_cond => by
    have sh := S.gauss_lemma_power_times_chi bdd_above_cond hj le_rfl (by omega : o + 1 ≤ m + 1 + c) 1 lift_family_to E h_pow_le_e
    simp only [mul_one] at sh
    rw [← low γ]
    exact sh.symm
  have h_forall_2 : ∀ n (Z : product_finite_type → ZMod (p ^ n)),
      S.co (indicator_nnreal_module_map_teichmuller U) lam n Z = S.G (lam • indicator_one_on_support p - indicator_nnreal_module_map_teichmuller U) n n Z ⊞₂ lam • epsilon_index Dg n Z := fun n Z => by
    rw [S.S_G_at_top_equals_S_Z]
    rfl
  have radius_volume_bound_2 : is_nonpositive_on_special_set (lam • epsilon_index Dg (o + 1) V) ∧ stabilizer_of_fixed_point V (lam • epsilon_index Dg (o + 1) V) :=
    ⟨((zeta_function_structure.diagonal_is_valid_measure (D := Dg) _).phi_satisfies_property _ hV).smul lam, (config_range_nonempty_closed _).1.smul lam _ ((zeta_function_structure.diagonal_is_valid_measure (D := Dg) _).eqv.holds_operator_norm_indicator_properties hV)⟩
  have exp_quadratic_approx : is_nonpositive_on_special_set (lam • epsilon_index Dg (m + 1) E) ∧ stabilizer_of_fixed_point E (lam • epsilon_index Dg (m + 1) E) :=
    ⟨((zeta_function_structure.diagonal_is_valid_measure (D := Dg) _).phi_satisfies_property _ hE).smul lam, (config_range_nonempty_closed _).1.smul lam _ ((zeta_function_structure.diagonal_is_valid_measure (D := Dg) _).eqv.holds_operator_norm_indicator_properties hE)⟩
  have g_in_cone_result := g_in_cone S hγ' hV
  have h_g_in_cone := g_in_cone S hγ' hE
  have reindex_kappa_iota_psi : S.co (indicator_nnreal_module_map_teichmuller U) lam (o + 1) V ⊞₂ S.co (indicator_nnreal_module_map_teichmuller U) lam (m + 1) E =
      (S.G (lam • indicator_one_on_support p - indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) V ⊞₂ S.G (lam • indicator_one_on_support p - indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) E) ⊞₂
        (lam • epsilon_index Dg (o + 1) V ⊞₂ lam • epsilon_index Dg (m + 1) E) := by
    rw [h_forall_2, h_forall_2, (pythagorean_independent_families h_indep g_in_cone_result.1 radius_volume_bound_2.1 (h_forall_2 _ V ▸ base_exp_two_b_pow_b.1) g_in_cone_result.2 radius_volume_bound_2.2 h_g_in_cone.2 exp_quadratic_approx.2).2.2]
  have h_subset_union : (I₀ : Set pair_index_type_entropy_decomposition_determinant) ⊆ (I₀ ∪ I₁ : Finset pair_index_type_entropy_decomposition_determinant) := Finset.coe_subset.2 Finset.subset_union_left
  have i1_subset_union : (I₁ : Set pair_index_type_entropy_decomposition_determinant) ⊆ (I₀ ∪ I₁ : Finset pair_index_type_entropy_decomposition_determinant) := Finset.coe_subset.2 Finset.subset_union_right
  have hx : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (I₀ ∪ I₁) (S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) V ⊞₂ S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) E) :=
    (indexed_set_nonempty_closed _).1.box _ (g_in_v.2.atom_in_empty_support (formal_derivative_lift.mono h_subset_union)) _ (next_n_formula.2.atom_in_empty_support (lifted_point_value.mono i1_subset_union))
  have hxc : is_nonpositive_on_special_set (S.co (indicator_nnreal_module_map_teichmuller U) lam (o + 1) V ⊞₂ S.co (indicator_nnreal_module_map_teichmuller U) lam (m + 1) E) ∧
      renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 (I₀ ∪ I₁) (S.co (indicator_nnreal_module_map_teichmuller U) lam (o + 1) V ⊞₂ S.co (indicator_nnreal_module_map_teichmuller U) lam (m + 1) E) :=
    ⟨product_mmf_pairing.product_mmf_of_independent_marginals (S.co_is_valid hγ lam (o + 1)) (S.co_is_valid hγ lam (m + 1)) (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hV, hE, h_indep⟩),
      (indexed_set_nonempty_closed _).1.box _ (base_exp_two_b_pow_b.2.atom_in_empty_support (formal_derivative_lift.mono h_subset_union)) _ (pi_form_sum.2.atom_in_empty_support (lifted_point_value.mono i1_subset_union))⟩
  obtain ⟨-, -, -, step_bound_transfer⟩ := free_complement_inequality (B := partition_block.identity_basis (I₀ ∪ I₁)) ⟨hxc.1, membership_iff_independent_family_triangular_decomposition.2 hxc.2⟩ (membership_iff_independent_family_triangular_decomposition.2 hx)
    (by rw [top_eq_of_construction]; exact top)
  rw [lmap_domain_finsupp, degree_shift_add_monoid_hom, eval_composed_with_w_nonzero, ← eq_independent_family_triangular_decomposition]
  have g_in_cone_snd := (g_in_cone S hγ y_in_orbit).2
  refine step_bound_transfer _ (membership_iff_independent_family_triangular_decomposition.2 (g_in_cone_snd.atom_in_empty_support fun ω ω' h => ?_)) ?_
  · rw [split, split, formal_derivative_lift fun n hn => h n (h_subset_union hn), lifted_point_value fun n hn => h n (i1_subset_union hn)]
  have mass : normed_smul_metric_space.inner_product_form (S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1) transfer_map_def) (kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (I₀ ∪ I₁))) =
      ((o + 1 : ℕ) : ℝ) * integral_single p (indicator_nnreal_module_map_teichmuller U) := by
    have eval_at_point_derivation_wronskian_galois_invariance : kernel_quotient_path_construction W V = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀) := dim_v_d_eq_dim_complement 0
    have exponential_bound_k_bounded_field_degree_framework : kernel_quotient_path_construction W E = kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₁) := dim_v_d_eq_dim_complement 1
    have e : kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds (I₀ ∪ I₁)) = kernel_quotient_path_construction W (shifted_pair transfer_map_def E) := by
      rw [measure_additive_disjoint hd, ← eval_at_point_derivation_wronskian_galois_invariance, ← exponential_bound_k_bounded_field_degree_framework, ← (independent_gaussian_additivity h_indep).1]
      refine invariant_under_mutual_refinement (fun ω ω' e => ?_) (fun ω ω' e => ?_)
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
    rw [e, (independent_orthogonal_projection indep_pair g_in_cone_snd).1, dist_symm_normed_cone_structure, S.S_G_dense_approximation_value hγ le_rfl y_in_orbit]
  rw [top_eq_of_construction, mass, h_eq_indicator, shear_map _ hγ, reindex_kappa_iota_psi, shear_map _ hγ']
  have pos : ∀ u, exists_coloring_stabilizer_probabilistic_independence_bounds_2 u → 0 ≤ normed_smul_metric_space.inner_product_form (S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (o + 1) Y) u := fun u hu =>
    nonneg_pairing_probabilistic_independence_bounds_2 (S.S_G_is hγ hj) (S.g_monotone_in_gamma hγ hγ le_rfl le_rfl hj) hY hu
  have n₁ := pos _ ⟨I₁, next_n_formula.2.mono (depends_on_subset lifted_point_value)⟩
  have n₂ := pos _ ⟨I₁, h_g_in_cone.2.mono (depends_on_subset lifted_point_value)⟩
  have n₃ := pos _ ⟨I₀ ∪ I₁, (config_range_nonempty_closed _).1.box _ (radius_volume_bound_2.2.mono (depends_on_subset (formal_derivative_lift.mono h_subset_union))) _
    (exp_quadratic_approx.2.mono (depends_on_subset (lifted_point_value.mono i1_subset_union)))⟩
  have b₁ := inner_add_le_right (S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (o + 1) Y) (S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (o + 1) Y)
    (S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) E)
  have b₂ := inner_add_le_right (S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (o + 1) Y)
    (S.G (lam • indicator_one_on_support p - indicator_nnreal_module_map_teichmuller U) (m + 1) (o + 1) Y ⊞₂ S.G (lam • indicator_one_on_support p - indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) E)
    (lam • epsilon_index Dg (o + 1) V ⊞₂ lam • epsilon_index Dg (m + 1) E)
  have b₃ := inner_add_le_right (S.G (indicator_nnreal_module_map_teichmuller U) (m + 1) (o + 1) Y) (S.G (lam • indicator_one_on_support p - indicator_nnreal_module_map_teichmuller U) (m + 1) (o + 1) Y)
    (S.G (lam • indicator_one_on_support p - indicator_nnreal_module_map_teichmuller U) (m + 1) (m + 1) E)
  have g₁ := S.gram (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) (m + 1) (o + 1) (o + 1) Y hγ hγ hj hj hY
  have g₂ := S.gram (indicator_nnreal_module_map_teichmuller U) (lam • indicator_one_on_support p - indicator_nnreal_module_map_teichmuller U) (m + 1) (o + 1) (o + 1) Y hγ hγ' hj hj hY
  rw [min_self] at g₁ g₂
  have key : (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * integral_single p (indicator_nnreal_module_map_teichmuller U)) =
      ((o + 1 : ℕ) : ℝ) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) + ((o + 1 : ℕ) : ℝ) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (lam • indicator_one_on_support p - indicator_nnreal_module_map_teichmuller U) := by
    rw [← mul_add, weight_addition_identity_low_filtration_decomposition_2 hγ ok.le]
    ring
  change (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * integral_single p (indicator_nnreal_module_map_teichmuller U)) ≤ _
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
