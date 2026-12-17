module

public import Proofs.filtration_measure_construction
public import Proofs.smoothed_dist_bounds
public import Proofs.galois_discrepancy_bound
public import Proofs.product_entropy_bounds
public import Proofs.energy_decomposition_bound_2
public import Proofs.projection_orth_decomp
public import Proofs.continuous_lub_selection
public import Proofs.normed_cone_structure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_error_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem derivative_product_rule_approximation_error_and_height_bounds (E : main_structure_spectral_character_approximation L) (F : E.filtration_data_diophantine_approximation_main_10) (o : product_finite_type) :
    E.w.twisted_module_map 1 (F.X.X 0) o = 1 * E.w.twisted_module_map 1 F.X.select_vector o + (F.S.Ω : 𝓞 L) * lift_vec_to_O (E.w.basis_poly_term 1) (F.X.V o) := by
  have complex_sign_to_zmod2 : ∀ c, (((F.X.X 0 o c).val : ℕ) : ℤ) =
      (F.S.Ω : ℤ) * ((F.X.V o c).val : ℤ) + ((F.X.select_vector o c).val : ℤ) := by
    intro c
    have h_subset_orbit : (F.X.select_vector o c).val < F.S.Ω := ZMod.val_lt _
    have hV : (F.X.V o c).val < F.S.max_power_def := ZMod.val_lt _
    have hlt : F.S.Ω * (F.X.V o c).val + (F.X.select_vector o c).val < F.S.N 0 := by
      rw [modular_action_structure.modular_frame_parameters.parameter_structure_modular_frame_parameters.S_N_zero_eq_omega]
      nlinarith
    have hX : F.X.X 0 o c = ((F.S.Ω * (F.X.V o c).val + (F.X.select_vector o c).val : ℕ) : ZMod (F.S.N 0)) := by
      simp [modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.X, modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.local_coefficient, modular_action_structure.modular_frame_parameters.local_data_modular_frame_parameters.T,
        modular_action_structure.modular_frame_parameters.prop_to_sign]
    rw [hX, ZMod.val_natCast_of_lt hlt]
    push_cast
    ring
  show (∑ c, (((F.X.X 0 o c).val : ℕ) : ℤ) • E.w.basis_poly_term 1 c) =
    1 * (∑ c, (((F.X.select_vector o c).val : ℕ) : ℤ) • E.w.basis_poly_term 1 c) +
      (F.S.Ω : 𝓞 L) * ∑ c, (((F.X.V o c).val : ℕ) : ℤ) • E.w.basis_poly_term 1 c
  rw [one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [complex_sign_to_zmod2 c]
  simp only [add_smul, mul_smul, zsmul_eq_mul, Int.cast_natCast]
  ring

theorem approximation_error_bound_approximation_error_and_height_bounds (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ F : E.filtration_data_diophantine_approximation_main_10, E.closeness_condition F.m F.r (E.Z ^ k')⁻¹ (E.weighted_step_function F.v) →
      E.S.b (F.B ⊞₂ kernel_quotient_path_construction E.w.W F.X.V) (E.S.base_point F.sigma_plus_vertex) ≤
        E.S.b (F.top_element_construction_elements_and_measures ⊞₂ kernel_quotient_path_construction E.w.W F.X.V) (E.S.base_point F.sigma_plus_vertex) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨0, k + 5, fun E hE F _ => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos analytic_approx
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos jac_det_field
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  have h_proper_analytic_2 : uniform_random_variable (shifted_pair F.X.select_vector F.X.V) := by
    let f : vec_mod_q E.w.D F.S.Ω × vec_mod_q E.w.D F.S.max_power_def × ((j : Fin F.S.r) → vec_mod_q E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → vec_mod_q E.w.D F.S.frame_determinant_bounded) →+ vec_mod_q E.w.D F.S.Ω × vec_mod_q E.w.D F.S.max_power_def :=
      (AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)
    have hf : Function.Surjective f := by
      rintro ⟨x, v⟩
      exact ⟨(x, v, 0, 0), rfl⟩
    exact uniform_random_variable.comp F.X.unit_interval_measure (surjective_add_hom_is_measurable f hf)
  have h_subset_orbit : uniform_random_variable F.X.select_vector := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_proper_analytic_2).1
  have hV : uniform_random_variable F.X.V := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_proper_analytic_2).2.1
  have h_log_height_nonneg_4 : uniform_random_variable (F.X.X 0) := by
    have h := F.X.measurable_split_coordinates 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → vec_mod_q E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → vec_mod_q E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → vec_mod_q E.w.D F.S.frame_determinant_bounded) →+
        vec_mod_q E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => vec_mod_q E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => vec_mod_q E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => vec_mod_q E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact uniform_random_variable.comp h (surjective_add_hom_is_measurable g hg)
  have covering_cond := F.existence_of_threshold_c_top.2.2.2.2
  have h_nested_field := F.h_param_constraint.2.2.2.2
  have h_ineq_11 : (Fintype.card E.w.D : ℝ) * Real.log F.S.max_power_def ≤ E.sc.T := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) covering_cond.2
    apply Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
    rw [modular_action_structure.modular_frame_parameters.parameter_structure_modular_frame_parameters.S_N_zero_eq_omega]
    exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
  have special_repr_impl : H F.X.V ≤ E.sc.T ^ 2 := by
    rw [hV.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    nlinarith
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hcR
  have h_main_2 : spectral_character_approximation.chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m (E.weighted_step_function F.v) :=
    ⟨F.existence_of_threshold_c_top.1, F.existence_of_threshold_c_top.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, F.existence_of_threshold_c_top.2.2.2.1⟩
  have hpr : probability_x (fun o => E.w.twisted_module_map 1 (F.X.X 0) o ≠
      1 * E.w.twisted_module_map 1 F.X.select_vector o + (F.S.Ω : 𝓞 L) * lift_vec_to_O (E.w.basis_poly_term 1) (F.X.V o)) ≤ E.sc.τ / 8 := by
    have h0 : (fun o => E.w.twisted_module_map 1 (F.X.X 0) o ≠
        1 * E.w.twisted_module_map 1 F.X.select_vector o + (F.S.Ω : 𝓞 L) * lift_vec_to_O (E.w.basis_poly_term 1) (F.X.V o)) = fun _ => False :=
      funext fun o => by rw [derivative_product_rule_approximation_error_and_height_bounds E F o]; simp
    rw [h0]
    have hp0 : probability_x (fun _ : product_finite_type => False) = 0 := by simp [probability_x]
    rw [hp0]
    exact div_nonneg E.sc.tau_positive_2.le (by norm_num)
  have hd : dist (F.B ⊞₂ kernel_quotient_path_construction E.w.W F.X.V) (F.top_element_construction_elements_and_measures ⊞₂ kernel_quotient_path_construction E.w.W F.X.V) ≤ E.sc.e * E.sc.T ^ 2 :=
    spectral_character_approximation.sieve_data_structure_spectral_character_approximation.dist_bound_with_local_map E.ℛ hc1 h_main_2 h_nested_field covering_cond h_proper_analytic_2 h_log_height_nonneg_4 special_repr_impl 1 (Or.inl rfl)
      (fun v => (F.S.Ω : 𝓞 L) * lift_vec_to_O (E.w.basis_poly_term 1) v) hpr
  have hvol : E.S.pair_equiv_fin_mul.lub_value (E.S.pair_equiv_fin_mul.base_point F.sigma_plus_vertex) = 0 := (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound F.sigma_plus_vertex F.sigma_plus_vertex).2.1
  have hlip := (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound (F.B ⊞₂ kernel_quotient_path_construction E.w.W F.X.V) (F.top_element_construction_elements_and_measures ⊞₂ kernel_quotient_path_construction E.w.W F.X.V)).2.2.2.2
    (E.S.pair_equiv_fin_mul.base_point F.sigma_plus_vertex) filtration_data_field_galois_approximation.o hvol E.S.pair_equiv_fin_mul.rank_zero_eq_zero
  rw [E.S.pair_equiv_fin_mul.b_at_origin_is_zero, E.S.pair_equiv_fin_mul.b_at_origin_is_zero, sub_self, sub_zero] at hlip
  have hno : dist (E.S.pair_equiv_fin_mul.base_point F.sigma_plus_vertex) filtration_data_field_galois_approximation.o ≤ norm_from_origin F.sigma_plus_vertex := by
    have h1 := (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound F.sigma_plus_vertex 0).1
    rw [E.S.pair_equiv_fin_mul.zero_equals_origin] at h1
    exact h1.trans (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist E.S.pair_equiv_fin_mul.sub_unit_trivial _ _)
  have h_val_ideal := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist E.S.pair_equiv_fin_mul.sub_unit_trivial (F.B ⊞₂ kernel_quotient_path_construction E.w.W F.X.V) (F.top_element_construction_elements_and_measures ⊞₂ kernel_quotient_path_construction E.w.W F.X.V)
  have key : E.S.pair_equiv_fin_mul.b (F.B ⊞₂ kernel_quotient_path_construction E.w.W F.X.V) (E.S.pair_equiv_fin_mul.base_point F.sigma_plus_vertex) -
      E.S.pair_equiv_fin_mul.b (F.top_element_construction_elements_and_measures ⊞₂ kernel_quotient_path_construction E.w.W F.X.V) (E.S.pair_equiv_fin_mul.base_point F.sigma_plus_vertex) ≤
      dist (F.B ⊞₂ kernel_quotient_path_construction E.w.W F.X.V) (F.top_element_construction_elements_and_measures ⊞₂ kernel_quotient_path_construction E.w.W F.X.V) * norm_from_origin F.sigma_plus_vertex :=
    (le_abs_self _).trans (hlip.trans (mul_le_mul h_val_ideal hno dist_nonneg (dist_nonneg.trans h_val_ideal)))
  have h_sigma_exists : 0 ≤ F.σ 0 := by
    have h := F.sigma_antitone (Nat.zero_le F.r)
    rw [F.flow_inv_invariant F.r le_rfl] at h
    exact h
  have h_kernel_bound_2 : ∀ j, norm_from_origin (kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) F.X.select_vector)) ≤ √E.sc.T := fun j =>
    additive_combinatorics_sieve.Field.field_galois_approximation.galois_discrepancy_bounds.single_map_norm_bound E.w h_subset_orbit
      (fun x => basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ (j + 1)) (lift_vec_to_O (E.w.basis_poly_term 1) x)) h_nested_field.2
  have hPi : norm_from_origin (E.weighted_sum_motive F.σ F.r F.X.select_vector) ≤ F.σ 0 * √E.sc.T := by
    unfold main_structure_spectral_character_approximation.weighted_sum_motive
    refine (additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.product_metric_entropy_bounds.finset_sum_norm_triangle _ _).trans ?_
    have hsum : ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) = F.σ 0 := by
      rw [Finset.sum_range_sub' F.σ F.r, F.flow_inv_invariant F.r le_rfl, sub_zero]
    calc ∑ j ∈ Finset.range F.r, norm_from_origin ((F.σ j - F.σ (j + 1)).toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) F.X.select_vector))
        ≤ ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) * √E.sc.T := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hdj : 0 ≤ F.σ j - F.σ (j + 1) := sub_nonneg.mpr (F.sigma_antitone (Nat.le_succ j))
          rw [normed_smul_metric_space.norm_smul_nnreal, Real.coe_toNNReal _ hdj]
          exact mul_le_mul_of_nonneg_left (h_kernel_bound_2 j) hdj
      _ = F.σ 0 * √E.sc.T := by rw [← Finset.sum_mul, hsum]
  have hsq : √E.sc.T ≤ E.sc.T := by
    calc √E.sc.T ≤ √(E.sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = E.sc.T := Real.sqrt_sq valuation_subring_integral.le
  have h_sigma_vertex_bound : norm_from_origin F.sigma_plus_vertex ≤ 2 * (E.g.β * E.Z) * E.sc.T := by
    have hVn : norm_from_origin (kernel_quotient_path_construction E.w.W F.X.V) ≤ √E.sc.T := additive_combinatorics_sieve.Field.field_galois_approximation.galois_discrepancy_bounds.single_map_norm_bound E.w hV id h_ineq_11
    have h1 : norm_from_origin F.sigma_plus_vertex ≤ norm_from_origin (E.weighted_sum_motive F.σ F.r F.X.select_vector) + norm_from_origin ((F.σ 0).toNNReal • kernel_quotient_path_construction E.w.W F.X.V) :=
      entropy_decomposition_determinant.probabilistic_independence_bounds.iterated_step.norm_subadditive_norm_group_action_properties (E.weighted_sum_motive F.σ F.r F.X.select_vector) ((F.σ 0).toNNReal • kernel_quotient_path_construction E.w.W F.X.V)
    rw [normed_smul_metric_space.norm_smul_nnreal, Real.coe_toNNReal _ h_sigma_exists] at h1
    have sigma_fixes_beta := F.filtration_bound 0
    have h_mul_le_26 := Real.sqrt_nonneg E.sc.T
    nlinarith [mul_le_mul_of_nonneg_left hVn h_sigma_exists, mul_le_mul_of_nonneg_right sigma_fixes_beta h_mul_le_26,
      mul_le_mul_of_nonneg_left hsq (mul_nonneg beta_ne_zero.le h_z_nonneg.le)]
  have he : E.sc.e ≤ (E.sc.T ^ (k + 5))⁻¹ :=
    le_trans E.beta_T_bounds.1.1.1 (inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx hcR))
  have h_ramification_tower : E.sc.e * E.sc.T ^ (k + 5) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right he (pow_nonneg valuation_subring_integral.le (k + 5))
    rwa [inv_mul_cancel₀ (pow_pos valuation_subring_integral _).ne'] at h
  have he0 : 0 ≤ E.sc.e := E.sc.chain_edge_lengths_positive.le
  have h_pos_7 : 0 < E.Z ^ k := pow_pos h_z_nonneg k
  have h_one_le_pow_25 : E.Z ^ k * E.Z ≤ E.sc.T := by
    calc E.Z ^ k * E.Z = E.Z ^ (k + 1) := (pow_succ _ _).symm
      _ ≤ E.Z ^ (k + 5) := pow_le_pow_right₀ jac_det_field (by omega)
      _ ≤ E.sc.T := hZT
  have field_descent_to_polynomial : 2 * E.sc.T ^ 4 ≤ E.sc.T ^ (k + 5) := by
    calc 2 * E.sc.T ^ 4 ≤ E.sc.T * E.sc.T ^ 4 := by nlinarith [pow_pos valuation_subring_integral 4, E.sc.sc_T_lower_bound]
      _ = E.sc.T ^ 5 := by ring
      _ ≤ E.sc.T ^ (k + 5) := pow_le_pow_right₀ analytic_approx (by omega)
  have H_product_rule : dist (F.B ⊞₂ kernel_quotient_path_construction E.w.W F.X.V) (F.top_element_construction_elements_and_measures ⊞₂ kernel_quotient_path_construction E.w.W F.X.V) * norm_from_origin F.sigma_plus_vertex ≤
      E.g.β * (E.Z ^ k)⁻¹ := by
    have h1 : dist (F.B ⊞₂ kernel_quotient_path_construction E.w.W F.X.V) (F.top_element_construction_elements_and_measures ⊞₂ kernel_quotient_path_construction E.w.W F.X.V) * norm_from_origin F.sigma_plus_vertex ≤
        (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) :=
      mul_le_mul hd h_sigma_vertex_bound (norm_nonneg_normed_cone_structure_3 _) (mul_nonneg he0 (sq_nonneg _))
    have h3 : 2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z) ≤ 1 := by
      calc 2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z) ≤ 2 * E.sc.T ^ 3 * E.sc.e * E.sc.T :=
            mul_le_mul_of_nonneg_left h_one_le_pow_25 (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg valuation_subring_integral.le 3)) he0)
        _ = E.sc.e * (2 * E.sc.T ^ 4) := by ring
        _ ≤ E.sc.e * E.sc.T ^ (k + 5) := mul_le_mul_of_nonneg_left field_descent_to_polynomial he0
        _ ≤ 1 := h_ramification_tower
    have h2 : (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) * E.Z ^ k ≤ E.g.β := by
      calc (E.sc.e * E.sc.T ^ 2) * (2 * (E.g.β * E.Z) * E.sc.T) * E.Z ^ k
          = E.g.β * (2 * E.sc.T ^ 3 * E.sc.e * (E.Z ^ k * E.Z)) := by ring
        _ ≤ E.g.β * 1 := mul_le_mul_of_nonneg_left h3 beta_ne_zero.le
        _ = E.g.β := mul_one _
    rw [← div_eq_mul_inv, le_div_iff₀ h_pos_7]
    exact (mul_le_mul_of_nonneg_right h1 h_pos_7.le).trans h2
  show E.S.pair_equiv_fin_mul.b (F.B ⊞₂ kernel_quotient_path_construction E.w.W F.X.V) (E.S.pair_equiv_fin_mul.base_point F.sigma_plus_vertex) ≤
    E.S.pair_equiv_fin_mul.b (F.top_element_construction_elements_and_measures ⊞₂ kernel_quotient_path_construction E.w.W F.X.V) (E.S.pair_equiv_fin_mul.base_point F.sigma_plus_vertex) + E.g.β * (E.Z ^ k)⁻¹
  linarith [key, H_product_rule]

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_error_and_height_bounds

end
