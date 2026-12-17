module
public import Proofs.iterate_lift_matching
public import Proofs.lattice_distance_bound
public import Proofs.residual_geodesic_bound
public import Proofs.height_distance_bounds
public import Proofs.scaled_vertex_map_bounds
public import Proofs.lattice_approximation_bounds
public import Proofs.polynomial_degree_bounds
public import Proofs.height_displacement_bound
public import Proofs.lattice_pairing_reduction
public import Proofs.partition_existence
public import Proofs.height_scaling_bounds_2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


set_option maxHeartbeats 800000 in
theorem existence_of_K_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] (N : ℕ) [NeZero N]
    (reindexed_Q : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (reindexed_Q γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : ext_group_action_structure w.toExt)
    (p : place_type_measure_minkowski_constructions L) (S : dense_embedding_data w.tomasking_structure cp p) (Q : main_construction_data_lattice_approximation_and_height_bounds w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S),
    inner_product_form (S.residual_map (Q.xs Q.D.c₀)) (S.residual_map (Q.us Q.D.c₀)) ≤ inner_product_form Q.iterate_D_from_D Q.iterate_E_from_E + K * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ K * (Q.lattice_height_bound + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨10 ^ 6, by norm_num, ?_⟩
  intro w sc g c σ₀ i_two_ge_one alpha_plus_three_le_two_pow_i_two witt_vector_root_data hp_decomp index_type_d_lower_bound_one k_times_index_type_d_bounded_by choice_cubic_bound divides_power_of_two N k_times_bounded_by_power_of_two reindexed_Q choice_triple_product_bound_choice_cardinality_bounds_3 C gamma_two_lower_bound_one gamma2_upper_bound_by_two_pow_I2 cp p S Q
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  haveI : Nonempty C := ⟨Q.D.c₀⟩
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : 0 < sc.T := by linarith
  have beta_ne_zero : 0 < g.β := g.beta_pos_x
  have one_le_exp_beta : 1 ≤ g.β := by
    obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := Q.D.beta_T_bounds
    exact (one_le_pow₀ analytic_approx).trans h3
  have jac_det_field : 1 ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra := Q.h_structural_cond
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = sc.T⁻¹ := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact inv_pos.2 valuation_subring_integral
  have hx1 : x ≤ 1 := by rw [hx]; exact inv_le_one_of_one_le₀ analytic_approx
  have h_prod_ne_zero : x * sc.T = 1 := by rw [hx]; exact inv_mul_cancel₀ valuation_subring_integral.ne'
  have h_z_pow_eq : ∀ k : ℕ, sc.T ^ (-(k : ℤ)) = x ^ k := fun k => by
    rw [zpow_neg, zpow_natCast, hx, inv_pow]
  have hZT : Q.combined_structural_conditions_analytic_coordinate_subalgebra ≤ sc.T ^ 2 := by
    have h1 := Q.h_sc_le_threshold
    have h2 : sc.T ^ ((1 : ℝ) / 10) ≤ sc.T ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    rw [Real.rpow_two] at h2
    linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((p.1.P : ℕ) : ℝ) ^ Q.b := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = ((p.1.P : ℕ) : ℝ) ^ Q.b' := ⟨_, rfl⟩
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hA1 : 1 ≤ A := by rw [hA]; exact one_le_pow₀ hP1
  have lift_seq_eq_upper : 1 ≤ A' := by rw [hA']; exact one_le_pow₀ hP1
  have h_free_eval : A ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 := by rw [hA]; exact Q.pow_le.1
  have h_subalgebra_pow : A' ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 := by rw [hA']; exact Q.pow_le.2
  have hermitian_matrix_eq : ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ) = A := by rw [hA]; push_cast; ring
  have decode_ne_c : ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ) = A' := by rw [hA']; push_cast; ring
  have hnpos : 0 < (p.1.P : ℕ) ^ Q.b := pow_pos p.1.P.2.pos _
  have h_pow_pos_5 : 0 < (p.1.P : ℕ) ^ Q.b' := pow_pos p.1.P.2.pos _
  have hcoe : ∀ Lv : ℝ≥0, ((Lv / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) = Lv / A := fun Lv => by
    rw [NNReal.coe_div, NNReal.coe_natCast, hermitian_matrix_eq]
  have h_ratio_eq : ∀ Lv : ℝ≥0, ((Lv / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) = Lv / A' := fun Lv => by
    rw [NNReal.coe_div, NNReal.coe_natCast, decode_ne_c]
  have lipschitz_extension_eq : ∀ s z, martingale_type_via_monotone_linear_growth.lipschitz_extension s (((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) • z) Q.iterate_D_from_D =
      ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ) * martingale_type_via_monotone_linear_growth.lipschitz_extension ((prime_field_construction p.1.P).up Q.b s) z Q.D.def_height_bounds_and_constructions_2 := fun s z => by
    rw [(Q.beta_pull_scaling s z).1]; push_cast; ring
  have h_lipschitz_eq : ∀ s z, martingale_type_via_monotone_linear_growth.lipschitz_extension s (((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) • z) Q.iterate_E_from_E =
      ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ) * martingale_type_via_monotone_linear_growth.lipschitz_extension ((prime_field_construction p.1.P).up Q.b' s) z Q.E.def_height_bounds_and_constructions_2 := fun s z => by
    rw [(Q.beta_pull_scaling s z).2]; push_cast; ring
  have h_delta_bound_10 := Q.D.lower_endpoint_bound
  have h_obtain_mid := Q.D.lo_le
  have h_d_bound := Q.D.times_exp_le_beta_T_sq
  have h_exists_20 := Q.E.lower_endpoint_bound
  have h_e_bounded := Q.E.lo_le
  have h_result_14 := Q.E.times_exp_le_beta_T_sq
  obtain ⟨r_max_bound, r_max_bound_2⟩ : ∃ r : ℝ, r = max (A * Q.D.hi) (A' * Q.E.hi) := ⟨_, rfl⟩
  obtain ⟨r_eq_min, h_min_val⟩ : ∃ r : ℝ, r = min (A * Q.D.lo) (A' * Q.E.lo) := ⟨_, rfl⟩
  obtain ⟨h_beta_2, r_eq_min_2⟩ : ∃ r : ℝ, r = g.β * min A A' := ⟨_, rfl⟩
  have base_expansion_le : 1 ≤ min A A' := le_min hA1 lift_seq_eq_upper
  have minpoly_eq_adjoin : min A A' ≤ A := min_le_left _ _
  have min_le_right_3 : min A A' ≤ A' := min_le_right _ _
  have h_hi_le_hi_2 : A * Q.D.hi ≤ r_max_bound := r_max_bound_2 ▸ le_max_left _ _
  have h_hi_le_hi : A' * Q.E.hi ≤ r_max_bound := r_max_bound_2 ▸ le_max_right _ _
  have h_le_min : r_eq_min ≤ A * Q.D.lo := h_min_val ▸ min_le_left _ _
  have h_shifted_family_eq : r_eq_min ≤ A' * Q.E.lo := h_min_val ▸ min_le_right _ _
  have h_ceil_bound_4 : g.β * A ≤ A * Q.D.lo := by
    rw [mul_comm A]; exact mul_le_mul_of_nonneg_right h_delta_bound_10 (by linarith)
  have g_beta_mul_a_le_a_mul_q_lo : g.β * A' ≤ A' * Q.E.lo := by
    rw [mul_comm A']; exact mul_le_mul_of_nonneg_right h_exists_20 (by linarith)
  have h_beta_le_shifted : g.β ≤ r_eq_min := by
    rw [h_min_val]
    exact le_min ((le_mul_of_one_le_right beta_ne_zero.le hA1).trans h_ceil_bound_4)
      ((le_mul_of_one_le_right beta_ne_zero.le lift_seq_eq_upper).trans g_beta_mul_a_le_a_mul_q_lo)
  have h_mem_image : g.β ≤ h_beta_2 := by rw [r_eq_min_2]; exact le_mul_of_one_le_right beta_ne_zero.le base_expansion_le
  have h_leq_bound : h_beta_2 ≤ r_eq_min := by
    rw [r_eq_min_2, h_min_val]
    exact le_min ((mul_le_mul_of_nonneg_left minpoly_eq_adjoin beta_ne_zero.le).trans h_ceil_bound_4)
      ((mul_le_mul_of_nonneg_left min_le_right_3 beta_ne_zero.le).trans g_beta_mul_a_le_a_mul_q_lo)
  have h_bound_le_g_beta_a : h_beta_2 ≤ g.β * A := by rw [r_eq_min_2]; exact mul_le_mul_of_nonneg_left minpoly_eq_adjoin beta_ne_zero.le
  have beta_bound : h_beta_2 ≤ g.β * A' := by rw [r_eq_min_2]; exact mul_le_mul_of_nonneg_left min_le_right_3 beta_ne_zero.le
  have h_w_le_g_beta_q : r_max_bound ≤ g.β * Q.combined_structural_conditions_analytic_coordinate_subalgebra := by
    rw [r_max_bound_2, hA, hA']
    exact max_le Q.height_product_bound_2.1 Q.height_product_bound_2.2
  have h_card_bound_45 : r_max_bound ≤ g.β * sc.T ^ 2 := h_w_le_g_beta_q.trans (mul_le_mul_of_nonneg_left hZT beta_ne_zero.le)
  have snd_2 : r_max_bound ≤ Fintype.card C / 2 * r_eq_min := by
    rw [r_max_bound_2, h_min_val, hA, hA']
    exact Q.wide
  have h_shifted_nonneg : 0 < r_eq_min := by linarith
  have h_hi_nonneg : 0 < r_max_bound := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) h_hi_le_hi_2
  have a0_nonneg : 0 < h_beta_2 := by linarith
  obtain ⟨HI, h_coe_to_nnreal⟩ : ∃ t : ℝ≥0, (t : ℝ) = r_max_bound := ⟨r_max_bound.toNNReal, Real.coe_toNNReal _ h_hi_nonneg.le⟩
  obtain ⟨shifted_family, shifted_family_eq⟩ : ∃ t : ℝ≥0, (t : ℝ) = r_eq_min := ⟨r_eq_min.toNNReal, Real.coe_toNNReal _ h_shifted_nonneg.le⟩
  obtain ⟨a₀, c_zero_eq_a0⟩ : ∃ t : ℝ≥0, (t : ℝ) = h_beta_2 := ⟨h_beta_2.toNNReal, Real.coe_toNNReal _ a0_nonneg.le⟩
  obtain ⟨δ, h_local_choice⟩ : ∃ t : ℝ≥0, (t : ℝ) = x ^ 2 := ⟨(x ^ 2).toNNReal, Real.coe_toNNReal _ (by positivity)⟩
  obtain ⟨valuation_bound_submodule, valuation_bound_submodule_2⟩ : ∃ r : ℝ, r = norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨upper_sub, h_bound_56⟩ : ∃ r : ℝ, r = norm_from_origin (S.residual_map (Q.us Q.D.c₀)) ^ 2 := ⟨_, rfl⟩
  have h_val_bound_submodule : valuation_bound_submodule ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra := valuation_bound_submodule_2 ▸ Q.ball_bounds.1
  have upper_sub_le_bound : upper_sub ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra := h_bound_56 ▸ Q.ball_bounds.2.1
  have nat_mul_height : 0 ≤ norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) := dist_nonneg
  have h_v_nonneg : 0 ≤ norm_from_origin (S.residual_map (Q.us Q.D.c₀)) := dist_nonneg
  have hnx : norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra := height_scaling_ineq.sq_le_Z_implies_a_le_Z nat_mul_height Q.ball_bounds.1 jac_det_field
  have norm_sq_eq_3 : norm_from_origin (S.residual_map (Q.us Q.D.c₀)) ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra := height_scaling_ineq.sq_le_Z_implies_a_le_Z h_v_nonneg Q.ball_bounds.2.1 jac_det_field
  obtain ⟨o, ho⟩ : ∃ r : ℝ, r = h_beta_2 * (Q.combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 8 + 20 * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * g.β * x ^ 20 := ⟨_, rfl⟩
  obtain ⟨o₁, ho₁⟩ : ∃ r : ℝ, r = (Q.combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 8 := ⟨_, rfl⟩
  have d_def_2 : Q.D.o = 20 * g.β * x ^ 20 := by
    unfold lattice_search_data.o
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, h_z_pow_eq]
  have order_k_property : Q.E.o = 20 * g.β * x ^ 20 := by
    unfold lattice_search_data.o
    rw [show (-20 : ℤ) = -((20 : ℕ) : ℤ) by norm_num, h_z_pow_eq]
  have cast_expansion_eq : sc.T ^ (-8 : ℤ) = x ^ 8 := by rw [show (-8 : ℤ) = -((8 : ℕ) : ℤ) by norm_num, h_z_pow_eq]
  have h_last_result : 1 ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 := one_le_pow₀ jac_det_field
  have h_nonneg_10 : 0 ≤ x ^ 20 := by positivity
  have h_x_le_pow8 : 0 ≤ x ^ 8 := by positivity
  have do_nonzero : 0 ≤ Q.D.o := by rw [d_def_2]; positivity
  have q_e_o_nonneg : 0 ≤ Q.E.o := by rw [order_k_property]; positivity
  have h_proj_bound : A * Q.D.o ≤ o := by
    rw [d_def_2, ho]
    have h1 : A * (20 * g.β * x ^ 20) ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * (20 * g.β * x ^ 20) :=
      mul_le_mul_of_nonneg_right h_free_eval (by positivity)
    have h2 : 0 ≤ h_beta_2 * (Q.combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 8 := by positivity
    linarith
  have a'_q_le_o : A' * Q.E.o ≤ o := by
    rw [order_k_property, ho]
    have h1 : A' * (20 * g.β * x ^ 20) ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * (20 * g.β * x ^ 20) :=
      mul_le_mul_of_nonneg_right h_subalgebra_pow (by positivity)
    have h2 : 0 ≤ h_beta_2 * (Q.combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 8 := by positivity
    linarith
  have nonvanishing_integer_point : Q.D.o ≤ o := le_trans (le_mul_of_one_le_left do_nonzero hA1) h_proj_bound
  have h_elim_le_n : Q.E.o ≤ o := le_trans (le_mul_of_one_le_left q_e_o_nonneg lift_seq_eq_upper) a'_q_le_o
  have h_o_nonneg : 0 ≤ o := le_trans do_nonzero nonvanishing_integer_point
  have tail_sum_nonneg_3 : 0 ≤ o₁ := by rw [ho₁]; positivity
  have hh : ∀ v, Real.log (1 + NumberField.house (Q.D.ul v : L)) ≤ sc.T ^ 2 := fun v =>
    height_scaling_ineq.log_linear_bound_power_decay_estimates h_sc_lower_bound (NumberField.house_nonneg _) (Q.D.house_bound_by_infinite_places_place_valuation_product_bounds v)
  have twisted_complement : ∀ v v', Q.E.theta_automorphic_forms.τ • Q.D.ul v ≠ (Q.E.cur.cN v' : 𝓞 L) := by
    intro v v'
    have := Q.E.off v v'
    rwa [Q.term_yvutsn] at this
  have maps_to_approx : ∀ v, Q.E.def_height_bounds_and_constructions_4 v = Q.D.def_height_bounds_and_constructions_4 v := fun v => by
    unfold lattice_search_data.def_height_bounds_and_constructions_4
    rw [Q.X_eq, Q.term_yvutsn, Q.Y_apply]
  have h_finite_cover_eq : ∀ v, Q.E.field_access (fun o => (Q.E.def_height_bounds_and_constructions_4 v o, Q.E.theta_automorphic_forms.T₀ o)) =
      Q.D.field_access (fun o => (Q.D.def_height_bounds_and_constructions_4 v o, Q.D.theta_automorphic_forms.T₀ o)) := fun v => by
    show S.field_access _ = S.field_access _
    rw [maps_to_approx, Q.theta_level_eq]
  have subfield_gen_le : Q.E.field_access Q.E.Y = Q.D.field_access Q.D.Y := by
    show S.field_access _ = S.field_access _
    rw [Q.Y_apply]
  obtain ⟨B, hB, h_le_two_s_minus_t, height_product_bound_height_invariance_and_dependence⟩ := partition_existence_2.partition_existence Q.D
  have hB' : B.Is fun o => (Q.E.theta_automorphic_forms.X o, Q.E.theta_automorphic_forms.T₀ o, Q.E.Y o) := by
    rw [Q.X_eq, Q.theta_level_eq, Q.Y_apply]; exact hB
  choose sign_at_real_places integrality_under_hasse_derivative_property using Q.exists_lift_matching_D_and_E
  have hinj : Function.Injective fun v => ((sign_at_real_places v : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) := by
    intro a a' h
    have h1 : Q.D.def_height_bounds_and_constructions_3 a = Q.D.def_height_bounds_and_constructions_3 a' := by rw [← (integrality_under_hasse_derivative_property a).1, ← (integrality_under_hasse_derivative_property a').1]; exact congrArg _ h
    exact Q.D.inj (OnePoint.coe_injective h1)
  obtain ⟨g_at_base, hleft⟩ : ∃ g_at_base : OnePoint (algebraic_closure_zmod p.1.P) → C,
      ∀ v, g_at_base ((sign_at_real_places v : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) = v :=
    ⟨Function.invFun _, Function.leftInverse_invFun hinj⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset (OnePoint (algebraic_closure_zmod p.1.P)),
      V = Finset.univ.image fun v => ((sign_at_real_places v : algebraic_closure_zmod p.1.P) : OnePoint (algebraic_closure_zmod p.1.P)) := ⟨_, rfl⟩
  have inf_notin_v : (OnePoint.infty : OnePoint (algebraic_closure_zmod p.1.P)) ∉ V := by
    rw [hV]; simp
  have hcard : V.card = Fintype.card C := by
    rw [hV, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hq : 1 ≤ V.card := by rw [hcard]; exact Fintype.card_pos
  have hi_le_half_product : (HI : ℝ) ≤ V.card * shifted_family / 2 := by
    rw [h_coe_to_nnreal, shifted_family_eq, hcard]; linarith
  obtain ⟨Fs, h_fs⟩ : ∃ Fs : OnePoint (algebraic_closure_zmod p.1.P) → S.R.F,
      Fs = fun z => Q.D.field_access (fun o => (Q.D.def_height_bounds_and_constructions_4 (g_at_base z) o, Q.D.theta_automorphic_forms.T₀ o)) := ⟨_, rfl⟩
  obtain ⟨Φ, def_phi⟩ : ∃ Φ : OnePoint (algebraic_closure_zmod p.1.P) → S.R.F, Φ = fun z => S.residual_map (Q.xs (g_at_base z)) := ⟨_, rfl⟩
  obtain ⟨psi_alpha, h_psi_alpha⟩ : ∃ psi_alpha : OnePoint (algebraic_closure_zmod p.1.P) → S.R.F, psi_alpha = fun z => S.residual_map (Q.us (g_at_base z)) := ⟨_, rfl⟩
  have hFs : ∀ z ∈ V, Q.D.field_access Q.D.Y ⊞₂ Fs z = S.residual_map (B.top w.W) := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_fs, hleft]
    exact height_product_bound_height_invariance_and_dependence v
  have hΦ : ∀ z ∈ V, norm_from_origin (Φ z) ^ 2 = valuation_bound_submodule := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [def_phi, hleft, valuation_bound_submodule_2, Q.eval_eq_at_base_valuation_bounds_existence_2 v]
  have hu : ∀ z ∈ V, norm_from_origin (psi_alpha z) ^ 2 = upper_sub := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_psi_alpha, hleft, h_bound_56, Q.eval_eq_at_base_valuation_bounds_existence_3 v]
  have he : ∀ z ∈ V, inner_product_form (S.residual_map (Q.xs Q.D.c₀)) (S.residual_map (Q.us Q.D.c₀)) ≤ inner_product_form (Φ z) (psi_alpha z) := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [def_phi, h_psi_alpha, hleft]
    exact le_of_eq (Q.invariant_x v).symm
  have h_xi_pow_eq_one : norm_from_origin Q.iterate_D_from_D ^ 2 ≤ valuation_bound_submodule + o₁ := by
    obtain ⟨V₀, v_bound_2, hpr, pred_trace⟩ := Q.witt_congruence_2 Q.D.c₀
    have h := Q.D.height_squared_inequality (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) (hh Q.D.c₀) V₀ v_bound_2 hpr _ pred_trace
    rw [(Q.iterate_preserves_invariants (S.residual_map (Q.xs Q.D.c₀))).1, valuation_bound_submodule_2, ho₁]
    rw [cast_expansion_eq] at h
    have h2 : (norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) + 1) * x ^ 8 ≤ (Q.combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 8 :=
      mul_le_mul_of_nonneg_right (by linarith) h_x_le_pow8
    linarith
  have h_eta_nonneg_2 : norm_from_origin Q.iterate_E_from_E ^ 2 ≤ upper_sub + o₁ := by
    obtain ⟨V₀, v_bound_2, hpr, pred_trace⟩ := Q.witt_congruence_pair Q.D.c₀
    have h := Q.E.height_squared_inequality (Q.D.ul Q.D.c₀) (twisted_complement Q.D.c₀) (hh Q.D.c₀) V₀ v_bound_2 hpr _ pred_trace
    rw [(Q.iterate_preserves_invariants (S.residual_map (Q.us Q.D.c₀))).2.1, h_bound_56, ho₁]
    rw [cast_expansion_eq] at h
    have h2 : (norm_from_origin (S.residual_map (Q.us Q.D.c₀)) + 1) * x ^ 8 ≤ (Q.combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 8 :=
      mul_le_mul_of_nonneg_right (by linarith) h_x_le_pow8
    linarith
  have height_diff_bound : (HI : ℝ) * Q.D.def_height_bounds_and_constructions_5 - o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (HI • Q.D.field_access Q.D.Y) Q.iterate_D_from_D - Q.iterate_D_from_D.sup_value := by
    have ht := hcoe HI
    rw [h_coe_to_nnreal] at ht
    have hi_lower_bound : 1 ≤ Q.D.hi := by linarith
    have h1 : (1 : ℝ≥0) ≤ HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, ht, NNReal.coe_one, le_div_iff₀ (by linarith), one_mul]
      exact (le_mul_of_one_le_right (by linarith) hi_lower_bound).trans h_hi_le_hi_2
    have h2 : Q.D.hi ≤ ((HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) := by
      rw [ht, le_div_iff₀ (by linarith)]; linarith
    have h3 : ((HI / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [ht, div_le_iff₀ (by linarith)]
      exact h_card_bound_45.trans (le_mul_of_one_le_right (by positivity) hA1)
    have hc := Q.D.t_minus_o_le_height_diff _ h1 h2 h3
    have hl := height_scaling_ineq.height_scaling_inequality_lattice_approximation_and_height_bounds _ hnpos _ lipschitz_extension_eq (s := OnePoint.infty) (additive_combinatorics_sieve.Field.main_existence_theorem.frobenius_up_fixes_infinity (p.1.P : ℕ) Q.b)
      (Q.D.field_access Q.D.Y) HI Q.D.def_height_bounds_and_constructions_5 (Q.D.o - Q.D.def_height_bounds_and_constructions_2.sup_value) (by linarith)
    rw [hermitian_matrix_eq] at hl
    have main_theorem_assembly_3 : Q.iterate_D_from_D.sup_value = A * Q.D.def_height_bounds_and_constructions_2.sup_value := by rw [hA]; exact Q.pull_ratio_invariant.1
    rw [main_theorem_assembly_3]
    linarith
  have h_lipschitz_bound : (HI : ℝ) * Q.E.def_height_bounds_and_constructions_5 - o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (HI • Q.D.field_access Q.D.Y) Q.iterate_E_from_E - Q.iterate_E_from_E.sup_value := by
    have ht := h_ratio_eq HI
    rw [h_coe_to_nnreal] at ht
    have h_degree_lower_bound_2 : 1 ≤ Q.E.hi := by linarith
    have h1 : (1 : ℝ≥0) ≤ HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, ht, NNReal.coe_one, le_div_iff₀ (by linarith), one_mul]
      exact (le_mul_of_one_le_right (by linarith) h_degree_lower_bound_2).trans h_hi_le_hi
    have h2 : Q.E.hi ≤ ((HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) := by
      rw [ht, le_div_iff₀ (by linarith)]; linarith
    have h3 : ((HI / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [ht, div_le_iff₀ (by linarith)]
      exact h_card_bound_45.trans (le_mul_of_one_le_right (by positivity) lift_seq_eq_upper)
    have hc := Q.E.t_minus_o_le_height_diff _ h1 h2 h3
    rw [subfield_gen_le] at hc
    have hl := height_scaling_ineq.height_scaling_inequality_lattice_approximation_and_height_bounds _ h_pow_pos_5 _ h_lipschitz_eq (s := OnePoint.infty) (additive_combinatorics_sieve.Field.main_existence_theorem.frobenius_up_fixes_infinity (p.1.P : ℕ) Q.b')
      (Q.D.field_access Q.D.Y) HI Q.E.def_height_bounds_and_constructions_5 (Q.E.o - Q.E.def_height_bounds_and_constructions_2.sup_value) (by linarith)
    rw [decode_ne_c] at hl
    have main_theorem_assembly_3 : Q.iterate_E_from_E.sup_value = A' * Q.E.def_height_bounds_and_constructions_2.sup_value := by rw [hA']; exact Q.pull_ratio_invariant.2
    rw [main_theorem_assembly_3]
    linarith
  have lipschitz_approx : ∀ z ∈ V, (shifted_family : ℝ) * Q.D.extended_sum_with_sigma - o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension z (shifted_family • Fs z) Q.iterate_D_from_D := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_fs, hleft]
    have ht := hcoe shifted_family
    rw [shifted_family_eq] at ht
    have h1 : ((shifted_family / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.D.lo := by
      rw [ht, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.D.scaled_bound_for_vertex_map v _ h1
    have hl := height_scaling_ineq.height_scaling_inequality_lattice_approximation_and_height_bounds _ hnpos _ lipschitz_extension_eq (integrality_under_hasse_derivative_property v).1 _ shifted_family Q.D.extended_sum_with_sigma Q.D.o hc
    rw [hermitian_matrix_eq] at hl
    linarith
  have h_lipschitz_bound_5 : ∀ z ∈ V, (shifted_family : ℝ) * Q.E.extended_sum_with_sigma - o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension z (shifted_family • Fs z) Q.iterate_E_from_E := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_fs, hleft]
    have ht := h_ratio_eq shifted_family
    rw [shifted_family_eq] at ht
    have h1 : ((shifted_family / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.lo := by
      rw [ht, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.E.scaled_bound_for_vertex_map v _ h1
    rw [h_finite_cover_eq v] at hc
    have hl := height_scaling_ineq.height_scaling_inequality_lattice_approximation_and_height_bounds _ h_pow_pos_5 _ h_lipschitz_eq (integrality_under_hasse_derivative_property v).2 _ shifted_family Q.E.extended_sum_with_sigma Q.E.o hc
    rw [decode_ne_c] at hl
    linarith
  have h_approx_bound_25 : ∀ z ∈ V, ((δ * a₀ : ℝ≥0) : ℝ) * valuation_bound_submodule - o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension z ((δ * a₀) • Φ z) Q.iterate_D_from_D := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [def_phi, hleft]
    obtain ⟨V₀, v_bound_2, hpr, pred_trace⟩ := Q.witt_congruence_2 v
    have ht := hcoe (δ * a₀)
    have hypotheses_imply_all_satisfying : ((δ * a₀ : ℝ≥0) : ℝ) = x ^ 2 * h_beta_2 := by rw [NNReal.coe_mul, h_local_choice, c_zero_eq_a0]
    rw [hypotheses_imply_all_satisfying] at ht
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le hx1
    have h1 : ((δ * a₀ / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.D.theta_automorphic_forms.scaled_power_matrix := by
      rw [ht, Q.consistency_eq_beta, div_le_iff₀ (by linarith)]
      exact (mul_le_of_le_one_left a0_nonneg.le hx2).trans h_bound_le_g_beta_a
    have hc := Q.D.height_inequality_scaled (Q.D.ul v) (Q.D.off v) (hh v) v rfl V₀ v_bound_2 hpr (Q.xs v) pred_trace _ h1
    rw [Q.eval_eq_at_base_valuation_bounds_existence_2 v, cast_expansion_eq, ← valuation_bound_submodule_2] at hc
    have hl := height_scaling_ineq.height_scaling_inequality_lattice_approximation_and_height_bounds _ hnpos _ lipschitz_extension_eq (integrality_under_hasse_derivative_property v).1 _ (δ * a₀) valuation_bound_submodule
      (((δ * a₀ / ((((p.1.P : ℕ) ^ Q.b : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) * (norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) + 1) * x ^ 8)
      (by linarith)
    rw [hermitian_matrix_eq, ht, hypotheses_imply_all_satisfying] at hl
    rw [hypotheses_imply_all_satisfying]
    have hE : A * (x ^ 2 * h_beta_2 / A * (norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) + 1) * x ^ 8) =
        x ^ 2 * h_beta_2 * (norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) + 1) * x ^ 8 := by
      field_simp
    have hb : x ^ 2 * h_beta_2 * (norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) + 1) * x ^ 8 ≤ h_beta_2 * (Q.combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 8 := by
      have h5 : x ^ 2 * (norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) + 1) ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra + 1 :=
        (mul_le_of_le_one_left (by linarith) hx2).trans (by linarith)
      have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left h5 (mul_nonneg a0_nonneg.le h_x_le_pow8)
      linarith
    have ho' : h_beta_2 * (Q.combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 8 ≤ o := by
      rw [ho]
      have : 0 ≤ 20 * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * g.β * x ^ 20 := by positivity
      linarith
    linarith
  have lipschitz_bound : ∀ z ∈ V, (a₀ : ℝ) * upper_sub - o ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension z (a₀ • psi_alpha z) Q.iterate_E_from_E := by
    intro z hz
    rw [hV] at hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [h_psi_alpha, hleft]
    obtain ⟨V₀, v_bound_2, hpr, pred_trace⟩ := Q.witt_congruence_pair v
    have ht := h_ratio_eq a₀
    rw [c_zero_eq_a0] at ht
    have h1 : ((a₀ / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.theta_automorphic_forms.scaled_power_matrix := by
      rw [ht, Q.consistency_mask_eq, div_le_iff₀ (by linarith)]; linarith
    have hc := Q.E.height_inequality_scaled (Q.D.ul v) (twisted_complement v) (hh v) v (by rw [Q.term_yvutsn]) V₀ v_bound_2 hpr (Q.us v) pred_trace _ h1
    rw [Q.eval_eq_at_base_valuation_bounds_existence_3 v, cast_expansion_eq, ← h_bound_56] at hc
    have hl := height_scaling_ineq.height_scaling_inequality_lattice_approximation_and_height_bounds _ h_pow_pos_5 _ h_lipschitz_eq (integrality_under_hasse_derivative_property v).2 _ a₀ upper_sub
      (((a₀ / ((((p.1.P : ℕ) ^ Q.b' : ℕ)) : ℝ≥0) : ℝ≥0) : ℝ) * (norm_from_origin (S.residual_map (Q.us Q.D.c₀)) + 1) * x ^ 8)
      (by linarith)
    rw [decode_ne_c, ht] at hl
    have hE : A' * (h_beta_2 / A' * (norm_from_origin (S.residual_map (Q.us Q.D.c₀)) + 1) * x ^ 8) =
        h_beta_2 * (norm_from_origin (S.residual_map (Q.us Q.D.c₀)) + 1) * x ^ 8 := by
      field_simp
    have hb : h_beta_2 * (norm_from_origin (S.residual_map (Q.us Q.D.c₀)) + 1) * x ^ 8 ≤ h_beta_2 * (Q.combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 8 := by
      have h5 : norm_from_origin (S.residual_map (Q.us Q.D.c₀)) + 1 ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra + 1 := by linarith
      have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left h5 (mul_nonneg a0_nonneg.le h_x_le_pow8)
      linarith
    have ho' : h_beta_2 * (Q.combined_structural_conditions_analytic_coordinate_subalgebra + 1) * x ^ 8 ≤ o := by
      rw [ho]
      have : 0 ≤ 20 * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 3 * g.β * x ^ 20 := by positivity
      linarith
    linarith
  have h_mul_div_le : ∀ m : ℝ, 0 ≤ m → r_max_bound * (m / (g.β * sc.T ^ 2)) ≤ m := fun m hm => by
    rw [← mul_div_assoc]
    exact div_le_of_le_mul₀ (by positivity) hm (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h_card_bound_45 hm)
  have height_bound_ineq : -(HI : ℝ) * (Q.D.extended_sum_with_sigma + Q.D.def_height_bounds_and_constructions_5) - o ≤
      (HI : ℝ) * inner_product_form Q.iterate_D_from_D (martingale_type_via_monotone_linear_growth.c_of_sub_eval (prime_field_construction p.1.P) (S.residual_map (B.tag_negate w.W))) := by
    have hneg := Q.D.root_lower_bound B hB
    rw [← (Q.iterate_preserves_invariants (S.residual_map (B.tag_negate w.W))).2.2.1] at hneg
    have h1 := mul_le_mul_of_nonneg_left hneg h_hi_nonneg.le
    have h2 := h_mul_div_le _ do_nonzero
    rw [h_coe_to_nnreal]
    linarith
  have h_inner_product_bound_6 : -(HI : ℝ) * (Q.E.extended_sum_with_sigma + Q.E.def_height_bounds_and_constructions_5) - o ≤
      (HI : ℝ) * inner_product_form Q.iterate_E_from_E (martingale_type_via_monotone_linear_growth.c_of_sub_eval (prime_field_construction p.1.P) (S.residual_map (B.tag_negate w.W))) := by
    have hneg := Q.E.root_lower_bound B hB'
    rw [← (Q.iterate_preserves_invariants (S.residual_map (B.tag_negate w.W))).2.2.2] at hneg
    have h1 := mul_le_mul_of_nonneg_left hneg h_hi_nonneg.le
    have h2 := h_mul_div_le _ q_e_o_nonneg
    rw [h_coe_to_nnreal]
    linarith
  have shifted_pos : 0 < shifted_family := by rw [← NNReal.coe_pos, shifted_family_eq]; exact h_shifted_nonneg
  have h_hi_pos : 0 < HI := by rw [← NNReal.coe_pos, h_coe_to_nnreal]; exact h_hi_nonneg
  have h_delta_2 : 0 < δ := by rw [← NNReal.coe_pos, h_local_choice]; positivity
  have hδ1 : δ ≤ 1 := by rw [← NNReal.coe_le_coe, h_local_choice, NNReal.coe_one]; exact pow_le_one₀ hx0.le hx1
  have h_a0_pos : 0 < a₀ := by rw [← NNReal.coe_pos, c_zero_eq_a0]; exact a0_nonneg
  have h_a0_le_shifted : a₀ ≤ shifted_family := by rw [← NNReal.coe_le_coe, c_zero_eq_a0, shifted_family_eq]; exact h_leq_bound
  have key := main_distance_bound_lattice_approximation_and_height_bounds (K := algebraic_closure_zmod p.1.P) (M := S.R) (p.1.P : ℕ) V inf_notin_v hq shifted_family HI δ a₀ shifted_pos h_hi_pos hi_le_half_product
    h_delta_2 hδ1 h_a0_pos h_a0_le_shifted h_o_nonneg tail_sum_nonneg_3 h_le_two_s_minus_t Fs Φ psi_alpha hFs Q.D.extended_sum_with_sigma Q.D.def_height_bounds_and_constructions_5 Q.E.extended_sum_with_sigma Q.E.def_height_bounds_and_constructions_5 valuation_bound_submodule upper_sub
    (inner_product_form (S.residual_map (Q.xs Q.D.c₀)) (S.residual_map (Q.us Q.D.c₀))) hΦ hu he Q.both_iterates_satisfy_property.1 Q.both_iterates_satisfy_property.2 h_xi_pow_eq_one h_eta_nonneg_2
    height_diff_bound h_lipschitz_bound lipschitz_approx h_lipschitz_bound_5 h_approx_bound_25 lipschitz_bound height_bound_ineq h_inner_product_bound_6
  rw [h_local_choice, c_zero_eq_a0] at key
  rw [ho, ho₁] at key
  rw [← hx]
  have hfin := height_scaling_ineq.upper_bound_on_S hx0 hx1 jac_det_field (by rw [valuation_bound_submodule_2]; positivity) (by rw [h_bound_56]; positivity) h_val_bound_submodule upper_sub_le_bound beta_ne_zero
    h_mem_image Q.nonneg_7
  refine le_trans key ?_
  rw [add_assoc, add_assoc]
  exact add_le_add (le_of_eq rfl) (by linarith [hfin])

end spectral_character_approximation.lattice_approximation_and_height_bounds
