module

public import Proofs.filtration_measure_construction
public import Proofs.energy_residual_bounds
public import Proofs.reduction_distance_bounds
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
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_error_and_height_bounds.bounded_approximant_coordinate_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_of_bounded_approximant_bounded_approximant_coordinate_decomposition : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.filtration_data_diophantine_approximation_main_10,
    F.B.step_mean = 0 ∧ norm_from_origin F.B ≤ E.Z ∧ (kernel_quotient_path_construction E.w.W F.X.V).step_mean = 0 ∧ norm_from_origin (kernel_quotient_path_construction E.w.W F.X.V) ≤ E.Z ^ 3 ∧
      dist (E.S.base_point F.sigma_plus_vertex) filtration_data_field_galois_approximation.o ≤ E.g.β * E.Z ^ 6 ∧ -(E.sc.e * E.sc.T ^ 2) ≤ inner_product_form F.B (kernel_quotient_path_construction E.w.W F.X.V) := by
  obtain ⟨c₀, hc₀⟩ := exists_uniform_residual_bound (L := L)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have h_disjoint_surj_4 : E.valid_encoding_structure_conditional_midpoint_protocol c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.nat_matrix_to_real := (le_max_right _ _).trans hE.1
  have one_point_weighted_sum_probabilistic_independence_bounds := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos jac_det_field
  have hZT : E.Z ^ 3 ≤ E.sc.T := (pow_le_pow_right₀ jac_det_field (le_max_right c₀ 3)).trans hE.2.1
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have half_pow_sq : ∀ n : ℕ, √(E.Z ^ (2 * n)) = E.Z ^ n := fun n => by
    rw [pow_mul', Real.sqrt_sq (pow_nonneg h_z_nonneg.le n)]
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
  have hmem : (F.B, F.B) ∈ pair_set_spectral_character_approximation E.ℛ E.g :=
    ⟨F.m, F.S.N 0, inferInstance, _, _, F.X.X 0, F.existence_of_threshold_c_top.1, F.existence_of_threshold_c_top.2.1, F.existence_of_threshold_c_top.2.2.2.1,
      F.existence_of_threshold_c_top.2.2.2.1, F.existence_of_threshold_c_top.2.2.2.2, h_log_height_nonneg_4, rfl⟩
  have b_le_approximation : F.B.step_mean = 0 := (E.indep.size _ _ hmem).1.1
  have h_polarization : norm_from_origin F.B ≤ E.Z :=
    sq_le (norm_nonneg_normed_cone_structure_3 _) h_z_nonneg.le (hc₀ E h_disjoint_surj_4 F.m (F.S.N 0) (E.weighted_step_function F.v) (F.X.X 0) F.existence_of_threshold_c_top h_log_height_nonneg_4)
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.lower_bound_on_M
  have h_divisor : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_log_bound_166 : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos h_z_nonneg
  have h_log_nonneg_35 : 0 ≤ Real.log E.Z := Real.log_nonneg jac_det_field
  have strong_approximation : (F.S.max_power_def : ℝ) ≤ (E.top : ℝ) := by
    have h1 : F.S.max_power_def ≤ F.S.N 0 := by
      rw [modular_action_structure.modular_frame_parameters.parameter_structure_modular_frame_parameters.S_N_zero_eq_omega]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
    have h2 : F.S.N 0 ≤ E.top :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.top_le
    exact_mod_cast h1.trans h2
  have h_ineq_11 : (Fintype.card E.w.D : ℝ) * Real.log F.S.max_power_def ≤ E.Z ^ 6 := by
    have h_cross_sum_pos : (0 : ℝ) < F.S.max_power_def := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
      rw [main_structure_spectral_character_approximation.top, Nat.cast_pow, Real.log_pow]
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hl : Real.log F.S.max_power_def ≤ Real.log (E.top : ℝ) := Real.log_le_log h_cross_sum_pos strong_approximation
    have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have h_root_subfield : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.max_power_def
        ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
      _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
          mul_le_mul hceil h_divisor (mul_nonneg hD0 h_root_subfield) (by positivity)
      _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left h_log_bound_166 (by positivity)
      _ ≤ E.Z ^ 6 := by
          have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ jac_det_field (by norm_num)
          have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
          rw [e]; linarith
  have h_finite_dim_sub : (kernel_quotient_path_construction E.w.W F.X.V).step_mean = 0 := (E.w.W.F_d_vanishes (kernel_quotient_valid hV.1)).1
  have hVn : norm_from_origin (kernel_quotient_path_construction E.w.W F.X.V) ≤ E.Z ^ 3 := by
    have h : norm_from_origin (kernel_quotient_path_construction E.w.W F.X.V) ≤ √(E.Z ^ (2 * 3)) := additive_combinatorics_sieve.Field.field_galois_approximation.galois_discrepancy_bounds.single_map_norm_bound E.w hV id h_ineq_11
    rwa [half_pow_sq] at h
  have analytic_const_impl : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 2 ^ Fintype.card E.w.D := Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast le_trans (by norm_num) E.lower_bound_on_M) _
    have h3 : (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast h1.le
    exact h3.trans (h2.trans E.pow_le)
  have exp_norm_bound_2 : (Fintype.card E.w.D : ℝ) * Real.log F.S.Ω ≤ E.Z ^ (2 * 2) := by
    have witt_map_in_graded_ideal : (1 : ℝ) ≤ F.S.Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    have one_le_upsilon_2 : (1 : ℝ) ≤ (E.Υ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    have h_omega_le : (F.S.Ω : ℝ) ≤ 2 * Real.exp (E.Z ^ 2) := le_trans (le_mul_of_one_le_right (by linarith) one_le_upsilon_2) F.omega_bound_5
    have nonvanishing_log_representation : Real.log F.S.Ω ≤ E.Z ^ 2 + 1 := by
      have h := Real.log_le_log (by linarith) h_omega_le
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
    have h_last_bound_3 : 0 ≤ Real.log F.S.Ω := Real.log_nonneg witt_map_in_graded_ideal
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.Ω ≤ E.Z * (E.Z ^ 2 + 1) :=
          mul_le_mul analytic_const_impl nonvanishing_log_representation h_last_bound_3 h_z_nonneg.le
      _ ≤ E.Z ^ (2 * 2) := by
          have h3 : E.Z ≤ E.Z ^ 3 := le_self_pow₀ jac_det_field (by norm_num)
          have e : E.Z ^ (2 * 2) = E.Z * E.Z ^ 3 := by ring
          have e2 : E.Z * (E.Z ^ 2 + 1) = E.Z ^ 3 + E.Z := by ring
          rw [e, e2]
          nlinarith [mul_le_mul_of_nonneg_right one_point_weighted_sum_probabilistic_independence_bounds (pow_nonneg h_z_nonneg.le 3)]
  have h_kernel_bound_2 : ∀ j, norm_from_origin (kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) F.X.select_vector)) ≤ E.Z ^ 2 := fun j => by
    have h : norm_from_origin (kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) F.X.select_vector)) ≤ √(E.Z ^ (2 * 2)) :=
      additive_combinatorics_sieve.Field.field_galois_approximation.galois_discrepancy_bounds.single_map_norm_bound E.w h_subset_orbit
        (fun x => basis_repr_to_zmod (E.w.basis_poly_term 1) (E.P ^ (j + 1)) (lift_vec_to_O (E.w.basis_poly_term 1) x)) exp_norm_bound_2
    rwa [half_pow_sq] at h
  have h_sigma_exists : 0 ≤ F.σ 0 := by
    have h := F.sigma_antitone (Nat.zero_le F.r)
    rw [F.flow_inv_invariant F.r le_rfl] at h
    exact h
  have hPi : norm_from_origin (E.weighted_sum_motive F.σ F.r F.X.select_vector) ≤ F.σ 0 * E.Z ^ 2 := by
    unfold main_structure_spectral_character_approximation.weighted_sum_motive
    refine (additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.product_metric_entropy_bounds.finset_sum_norm_triangle _ _).trans ?_
    have hsum : ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) = F.σ 0 := by
      rw [Finset.sum_range_sub' F.σ F.r, F.flow_inv_invariant F.r le_rfl, sub_zero]
    calc ∑ j ∈ Finset.range F.r, norm_from_origin ((F.σ j - F.σ (j + 1)).toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) F.X.select_vector))
        ≤ ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) * E.Z ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hdj : 0 ≤ F.σ j - F.σ (j + 1) := sub_nonneg.mpr (F.sigma_antitone (Nat.le_succ j))
          rw [normed_smul_metric_space.norm_smul_nnreal, Real.coe_toNNReal _ hdj]
          exact mul_le_mul_of_nonneg_left (h_kernel_bound_2 j) hdj
      _ = F.σ 0 * E.Z ^ 2 := by rw [← Finset.sum_mul, hsum]
  have h_sigma_vertex_bound : norm_from_origin F.sigma_plus_vertex ≤ E.g.β * E.Z ^ 6 := by
    have h1 : norm_from_origin F.sigma_plus_vertex ≤ norm_from_origin (E.weighted_sum_motive F.σ F.r F.X.select_vector) + norm_from_origin ((F.σ 0).toNNReal • kernel_quotient_path_construction E.w.W F.X.V) :=
      entropy_decomposition_determinant.probabilistic_independence_bounds.iterated_step.norm_subadditive_norm_group_action_properties (E.weighted_sum_motive F.σ F.r F.X.select_vector) ((F.σ 0).toNNReal • kernel_quotient_path_construction E.w.W F.X.V)
    rw [normed_smul_metric_space.norm_smul_nnreal, Real.coe_toNNReal _ h_sigma_exists] at h1
    have sigma_fixes_beta := F.filtration_bound 0
    have h_zsq_le_zcube : E.Z ^ 2 ≤ E.Z ^ 3 := pow_le_pow_right₀ jac_det_field (by norm_num)
    have h2 : F.σ 0 * E.Z ^ 2 + F.σ 0 * E.Z ^ 3 ≤ 2 * (E.g.β * E.Z) * E.Z ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left h_zsq_le_zcube h_sigma_exists, mul_le_mul_of_nonneg_right sigma_fixes_beta (pow_nonneg h_z_nonneg.le 3)]
    have h3 : 2 * (E.g.β * E.Z) * E.Z ^ 3 ≤ E.g.β * E.Z ^ 6 := by
      have e : 2 * (E.g.β * E.Z) * E.Z ^ 3 = E.g.β * (2 * E.Z ^ 4) := by ring
      have nonzero_weight_existence_main_implication_chains_2 : E.Z ^ 6 = E.Z ^ 4 * E.Z ^ 2 := by ring
      rw [e, nonzero_weight_existence_main_implication_chains_2]
      apply mul_le_mul_of_nonneg_left _ beta_ne_zero.le
      nlinarith [pow_pos h_z_nonneg 4]
    linarith [mul_le_mul_of_nonneg_left hVn h_sigma_exists]
  have hno : dist (E.S.pair_equiv_fin_mul.base_point F.sigma_plus_vertex) filtration_data_field_galois_approximation.o ≤ norm_from_origin F.sigma_plus_vertex := by
    have h1 := (E.S.pair_equiv_fin_mul.g_lipschitz_and_bilinear_bound F.sigma_plus_vertex 0).1
    rw [E.S.pair_equiv_fin_mul.zero_equals_origin] at h1
    exact h1.trans (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist E.S.pair_equiv_fin_mul.sub_unit_trivial _ _)
  have h_z_pow_6_le_t_sq : E.Z ^ 6 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (pow_nonneg h_z_nonneg.le 3) hZT 2
  have special_repr_impl : H F.X.V ≤ E.sc.T ^ 2 := by
    rw [hV.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    linarith
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hcR
  have h_main_2 : spectral_character_approximation.chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m (E.weighted_step_function F.v) :=
    ⟨F.existence_of_threshold_c_top.1, F.existence_of_threshold_c_top.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, F.existence_of_threshold_c_top.2.2.2.1⟩
  have hip : -(E.sc.e * E.sc.T ^ 2) ≤ inner_product_form F.B (kernel_quotient_path_construction E.w.W F.X.V) :=
    spectral_character_approximation.sieve_data_structure_spectral_character_approximation.lower_bound_y_x_z E.ℛ hc1 h_main_2 F.existence_of_threshold_c_top.2.2.2.2 h_log_height_nonneg_4 hV.1 special_repr_impl
  exact ⟨b_le_approximation, h_polarization, h_finite_dim_sub, hVn, hno.trans h_sigma_vertex_bound, hip⟩

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_error_and_height_bounds.bounded_approximant_coordinate_decomposition

end
