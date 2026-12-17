module

public import Proofs.weighted_sum_construction
public import Proofs.lattice_pairing_reduction
public import Proofs.frame_coefficient_transfer
public import Proofs.lattice_weight_antitone
public import Proofs.quotient_seminorm_projection
public import Proofs.independence_factorization
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.inner_product_identities

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.modular_action_structure.modular_frame_parameters independent_family_measure

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zero_smul_eq_zero_asymptotic_growth_and_weighted_sums {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (x : X) : (0 : ℝ≥0) • x = 0 :=
  inner_product_identities.eq_of_norm_sum_le_inner (by rw [normed_smul_metric_space.norm_smul_nnreal, inner_product_identities.inner_zero_right_normed_cone_structure_3, inner_product_identities.norm_zero_normed_cone_structure_3]; simp)

theorem initial_component_divisibility {S : parameter_structure_modular_frame_parameters} {D : Type} [Fintype D] [DecidableEq D] (X : local_data_modular_frame_parameters S D) :
    measurable_wrt (X.X 0) (shifted_pair X.select_vector X.V) := by
  intro ω ω' h
  simp only [shifted_pair, Prod.mk.injEq] at h
  funext c
  simp [local_data_modular_frame_parameters.X, local_data_modular_frame_parameters.local_coefficient, local_data_modular_frame_parameters.T, h.1, h.2]

theorem bilinear_form_swap_identity (E : main_structure_spectral_character_approximation L) (F : E.filtration_data_diophantine_approximation_main_10) :
    E.S.b F.B (E.S.base_point (base_plus_constant_weighted F)) = E.S.b F.B (E.S.base_point F.sigma_plus_vertex) := by
  have hU : uniform_random_variable (shifted_pair F.X.select_vector (shifted_pair F.X.V (shifted_pair F.X.A F.X.U))) := F.X.unit_interval_measure
  obtain ⟨h_subset_orbit, h_indep_bound_3, h_prob_indep_9⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  obtain ⟨hV, hAU, h_indep_pair_22⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_indep_bound_3
  obtain ⟨hA, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hAU
  have h_indep_25 : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (shifted_pair F.X.select_vector F.X.V) (shifted_pair F.X.A F.X.U) := (Indep.associativity_x h_prob_indep_9 h_indep_pair_22).1
  have indep_shifted_3 : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (shifted_pair F.X.select_vector F.X.V) F.X.A := h_indep_25.mono (indep_self _) (indep_left _ _)
  have h_proper_analytic_2 : uniform_random_variable (shifted_pair F.X.select_vector F.X.V) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_subset_orbit, hV, h_prob_indep_9.mono (indep_self _) (indep_left _ _)⟩
  have h_lift_preserves_pair : uniform_random_variable (shifted_pair F.X.A (shifted_pair F.X.select_vector F.X.V)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hA, h_proper_analytic_2, indep_shifted_3.symm⟩
  obtain ⟨u', hu', h_le_two_s_minus_t, -, transition_bound⟩ :=
    spectral_character_approximation.dense_embedding_data.complement_pair_existence (h := E.w.tomasking_structure) h_lift_preserves_pair (F.σ 0).toNNReal
  by_cases ht : (F.σ 0).toNNReal = 0
  · have h0 : (F.σ 0).toNNReal • kernel_quotient_path_construction E.w.W F.X.A = 0 := by rw [ht]; exact zero_smul_eq_zero_asymptotic_growth_and_weighted_sums _
    rw [show base_plus_constant_weighted F = F.sigma_plus_vertex ⊞₂ (F.σ 0).toNNReal • kernel_quotient_path_construction E.w.W F.X.A from rfl, h0, op_zero_right]
  have hu : field_galois_approximation.field_surj_onto E.w.tomasking_structure ((F.σ 0).toNNReal • kernel_quotient_path_construction E.w.W F.X.A) :=
    ⟨(path_x.F (Setoid.ker F.X.A)).scaling (F.σ 0).toNNReal,
      is_entropy_decomposition_determinant_3.scale (kernel_quotient_valid hA.1) (lt_of_le_of_ne (F.σ 0).toNNReal.2 (Ne.symm (by exact_mod_cast ht))),
      E.w.W.scale _ _ ht (kernel_quotient_valid hA.1)⟩
  have h_log_height_nonneg_4 : uniform_random_variable (F.X.X 0) := by
    have h0 := F.X.measurable_split_coordinates 0 (Nat.zero_le _)
    have h1 := (indep_pair_iff_probabilistic_independence_bounds_3.1 (indep_pair_iff_probabilistic_independence_bounds_3.1 h0).2.1).1
    exact (indep_pi_iff.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have h_cong_lift : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m (E.weighted_step_function F.v) :=
    ⟨F.existence_of_threshold_c_top.1, F.existence_of_threshold_c_top.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, F.existence_of_threshold_c_top.2.2.2.1⟩
  have hBN : is_nonpositive_on_special_set F.B := E.ℛ.apply_satisfies (F.X.X 0) h_cong_lift F.existence_of_threshold_c_top.2.2.2.2 h_log_height_nonneg_4
  have effective_transfer_property_holds : stabilizer_of_coloring (shifted_pair F.X.select_vector F.X.V) F.B :=
    stabilizer_of_coloring.mono (E.ℛ.fix (F.X.X 0) h_cong_lift F.existence_of_threshold_c_top.2.2.2.2 h_log_height_nonneg_4) (initial_component_divisibility F.X)
  have h_select : Loc F.X.select_vector := h_subset_orbit.1
  have hres : ∀ j : ℕ, measurable_wrt (E.lift_to_power (j + 1) F.X.select_vector) (shifted_pair F.X.select_vector F.X.V) := by
    intro j ω ω' h
    simp only [shifted_pair, Prod.mk.injEq] at h
    exact congrArg (fun x => basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ (j + 1)) (E.w.twisted_module_map 1 (fun _ => x) ω)) h.1
  have h_range_nonempty := (fixed_set_of_cocycle_nonempty_closed (X := E.w.W.M.F) (shifted_pair F.X.select_vector F.X.V)).1
  have stabilizer_fixed_5 : stabilizer_of_coloring (shifted_pair F.X.select_vector F.X.V) (E.weighted_sum_motive F.σ F.r F.X.select_vector) := by
    refine h_range_nonempty.span_of_finset_pairwise fun j _ => h_range_nonempty.smul _ _ ?_
    exact stabilizer_of_coloring.mono (W_Z_satisfies_predicate (h_proper_analytic_2.1.pair_relation_base (hres j))) (hres j)
  have h_vg_ne_zero : stabilizer_of_coloring (shifted_pair F.X.select_vector F.X.V) ((F.σ 0).toNNReal • kernel_quotient_path_construction E.w.W F.X.V) :=
    h_range_nonempty.smul _ _ (stabilizer_of_coloring.mono (W_Z_satisfies_predicate hV.1) (indep_right _ _))
  have h_stabilizer_21 : stabilizer_of_coloring (shifted_pair F.X.select_vector F.X.V) F.sigma_plus_vertex := h_range_nonempty.box _ stabilizer_fixed_5 _ h_vg_ne_zero
  have pow_le_house_pow := Ext.norm_add_nonneg_smul E.w.toExt
  have h_cone_prob_indep : convex_cone_with_addition {x : E.w.W.M.F | is_nonpositive_on_special_set x} := ⟨by
      have h0 := loc_implies_of_construction (W := E.w.W) (Loc.pair_relation_base hA.1 (Z' := fun _ : product_finite_type => ()) (fun _ _ _ => rfl))
      rwa [W_const_eq_zero] at h0, fun c x hx => pow_le_house_pow.2.2 c x hx, fun x hx y hy => pow_le_house_pow.2.1 x y hx hy⟩
  have h_nonpos_on_special_11 : is_nonpositive_on_special_set (E.weighted_sum_motive F.σ F.r F.X.select_vector) :=
    h_cone_prob_indep.span_of_finset_pairwise fun j _ => h_cone_prob_indep.smul _ _ (loc_implies_of_construction (h_proper_analytic_2.1.pair_relation_base (hres j)))
  have h_nonpos_sigma : is_nonpositive_on_special_set F.sigma_plus_vertex := h_cone_prob_indep.box _ h_nonpos_on_special_11 _ (h_cone_prob_indep.smul _ _ (loc_implies_of_construction hV.1))
  have ball_bounded_prop := spectral_character_approximation.dense_embedding_data.bilinear_shift_identity E.S hu hu' h_le_two_s_minus_t (transition_bound _ h_nonpos_sigma h_stabilizer_21) (transition_bound _ hBN effective_transfer_property_holds) h_nonpos_sigma.step_mean hBN.step_mean
  have hip : inner_product_form F.B ((F.σ 0).toNNReal • kernel_quotient_path_construction E.w.W F.X.A) = 0 := by
    have : E.w.W.IsDense := Ext.is_dense_field_ext E.w.toExt
    rw [inner_product_identities.inner_smul_right_normed_cone_structure, (indep_conditional_expectation_orthogonality indep_shifted_3 effective_transfer_property_holds).2, mul_zero]
  rw [show base_plus_constant_weighted F = F.sigma_plus_vertex ⊞₂ (F.σ 0).toNNReal • kernel_quotient_path_construction E.w.W F.X.A from rfl, ball_bounded_prop, hip, add_zero]

end spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums

end
