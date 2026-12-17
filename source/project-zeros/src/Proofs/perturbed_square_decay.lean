module

public import Proofs.iterate_lift_matching
public import Proofs.height_distance_bounds
public import Proofs.lattice_approximation_bounds
public import Proofs.height_displacement_bound
public import Proofs.residual_geodesic_bound
public import Proofs.lattice_pairing_reduction
public import Proofs.swap_inequality_bound
public import Proofs.quadratic_form_increment
public import Proofs.frobenius_lift_properties
public import Proofs.real_power_inequality_bounds
public import Proofs.exponential_inequality_estimate
public import Proofs.lattice_valuation_relation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace square_bound_inequalities

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {reindexed_Q : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L}
  {S : dense_embedding_data w.tomasking_structure cp p}

theorem square_le_implies_le {x a : ℝ} (hx : 0 ≤ x) (ha : 1 ≤ a) (h : x ^ 2 ≤ a) : x ≤ a := by
  nlinarith

theorem perturbed_square_bound {n x combined_structural_conditions_analytic_coordinate_subalgebra T : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (h_combined_conditions : 1 ≤ combined_structural_conditions_analytic_coordinate_subalgebra) (hT : 100 ≤ T) (h_is_integral_14 : x ^ 2 ≤ combined_structural_conditions_analytic_coordinate_subalgebra)
    (h : n ^ 2 ≤ x ^ 2 + (x + 1) * T ^ (-8 : ℤ)) : n ≤ 2 * combined_structural_conditions_analytic_coordinate_subalgebra := by
  have cast_expansion_eq : T ^ (-8 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
  have h_zpow_nonneg : 0 ≤ T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  have hx' := square_le_implies_le hx h_combined_conditions h_is_integral_14
  have h2 : n ^ 2 ≤ (2 * combined_structural_conditions_analytic_coordinate_subalgebra) ^ 2 := by nlinarith
  nlinarith

end square_bound_inequalities

open square_bound_inequalities in
theorem exists_K_decay_estimate : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] (N : ℕ) [NeZero N]
    (reindexed_Q : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (reindexed_Q γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : ext_group_action_structure w.toExt)
    (p : place_type_measure_minkowski_constructions L) (S : dense_embedding_data w.tomasking_structure cp p) (Q : main_construction_data_lattice_approximation_and_height_bounds w sc g c σ₀ witt_vector_root_data hp_decomp N reindexed_Q C S),
    ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo) →
    inner_product_form Q.iterate_D_from_D Q.iterate_E_from_E ≤ inner_product_form (S.residual_map (Q.xs Q.D.c₀)) (S.residual_map Q.u') + K * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ K * (Q.lattice_height_bound + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  refine ⟨100, by norm_num, ?_⟩
  intro w sc g c σ₀ i_two_ge_one alpha_plus_three_le_two_pow_i_two witt_vector_root_data hp_decomp index_type_d_lower_bound_one k_times_index_type_d_bounded_by choice_cubic_bound divides_power_of_two N k_times_bounded_by_power_of_two reindexed_Q choice_triple_product_bound_choice_cardinality_bounds_3 C gamma_two_lower_bound_one gamma2_upper_bound_by_two_pow_I2 cp p S Q ha
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have hθ₀ := Q.nonneg_7
  have h_combined_conditions := Q.h_structural_cond
  have h_log_height_nonneg_4 : 0 ≤ Q.lattice_height_bound + sc.T⁻¹ := by have := inv_nonneg.2 (show (0 : ℝ) ≤ sc.T by linarith); linarith
  suffices log_bound_8 : inner_product_form Q.iterate_D_from_D Q.iterate_E_from_E ≤
      inner_product_form (S.residual_map (Q.xs Q.D.c₀)) (S.residual_map Q.u') + 100 * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 6 * (Q.lattice_height_bound + sc.T⁻¹) ^ ((1 : ℝ) / 8) by
    have reduction_coordinate_height_dichotomy : Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 6 ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ (100 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h_combined_conditions (by norm_num)
    have hXe : 0 ≤ (Q.lattice_height_bound + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg h_log_height_nonneg_4 _
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy (by norm_num : (0 : ℝ) ≤ 100)) hXe
    linarith
  obtain ⟨V₀, v_bound_2, hpr, pred_trace⟩ := Q.witt_congruence_2 Q.D.c₀
  have hlh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
    additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.real_power_inequalities.log_one_plus_h_le_T_sq_real_power_inequalities hT (NumberField.house_nonneg _) (Q.D.house_bound_by_infinite_places_place_valuation_product_bounds _)
  have h_n_le_d := lattice_search_data.height_squared_inequality (D := Q.D) (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hlh V₀ v_bound_2 hpr _ pred_trace
  have n_le_e := lattice_search_data.height_bound_with_swap (D := Q.E) Q.u' Q.swapped_valuation_cond
  have hnx := Q.ball_bounds.1
  have hny := Q.ball_bounds.2.2
  have h_ba_xi_le_one : norm_from_origin Q.D.def_height_bounds_and_constructions_2 ≤ 2 * Q.combined_structural_conditions_analytic_coordinate_subalgebra := perturbed_square_bound (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) h_combined_conditions hT hnx h_n_le_d
  have h_bound_117 : norm_from_origin Q.E.def_height_bounds_and_constructions_2 ≤ 2 * Q.combined_structural_conditions_analytic_coordinate_subalgebra := perturbed_square_bound (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) h_combined_conditions hT hny n_le_e
  have h_adic_bounded : norm_from_origin Q.iterate_D_from_D = norm_from_origin Q.D.def_height_bounds_and_constructions_2 := (Q.iterate_preserves_invariants (S.residual_map Q.u')).1
  have h_geometric_sum_eq_p : norm_from_origin Q.iterate_E_from_E = norm_from_origin Q.E.def_height_bounds_and_constructions_2 := (Q.iterate_preserves_invariants (S.residual_map Q.u')).2.1
  have h_dioph_approx_cond := square_le_implies_le (norm_nonneg_normed_cone_structure_3 _) h_combined_conditions hnx
  have h_pow_le_iff := square_le_implies_le (norm_nonneg_normed_cone_structure_3 _) h_combined_conditions hny
  rcases le_or_gt 1 (Q.lattice_height_bound + sc.T⁻¹) with hX1 | hX1
  ·
    have h1 := (abs_le.mp (inner_le_norm_mul_norm_normed_cone_structure_3 Q.iterate_D_from_D Q.iterate_E_from_E)).2
    have h2 := (abs_le.mp (inner_le_norm_mul_norm_normed_cone_structure_3 (S.residual_map (Q.xs Q.D.c₀)) (S.residual_map Q.u'))).1
    rw [h_adic_bounded, h_geometric_sum_eq_p] at h1
    have hXe : 1 ≤ (Q.lattice_height_bound + sc.T⁻¹) ^ ((1 : ℝ) / 8) := Real.one_le_rpow hX1 (by norm_num)
    have hZ2 : Q.combined_structural_conditions_analytic_coordinate_subalgebra * Q.combined_structural_conditions_analytic_coordinate_subalgebra ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 6 := by
      rw [← _root_.sq]
      exact pow_le_pow_right₀ h_combined_conditions (by norm_num)
    have hp1 : norm_from_origin Q.D.def_height_bounds_and_constructions_2 * norm_from_origin Q.E.def_height_bounds_and_constructions_2 ≤ 2 * Q.combined_structural_conditions_analytic_coordinate_subalgebra * (2 * Q.combined_structural_conditions_analytic_coordinate_subalgebra) :=
      mul_le_mul h_ba_xi_le_one h_bound_117 (norm_nonneg_normed_cone_structure_3 _) (by linarith)
    have hp2 : norm_from_origin (S.residual_map (Q.xs Q.D.c₀)) * norm_from_origin (S.residual_map Q.u') ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra * Q.combined_structural_conditions_analytic_coordinate_subalgebra :=
      mul_le_mul h_dioph_approx_cond h_pow_le_iff (norm_nonneg_normed_cone_structure_3 _) (by linarith)
    have h_z_nonneg : 0 ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 6 := by positivity
    have h3 := mul_le_mul_of_nonneg_left hXe h_z_nonneg
    nlinarith
  ·
    have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans Q.D.beta_T_bounds.1.2.2.2.1
    have beta_ne_zero : 0 < g.β := g.beta_pos_x
    have h_cc_nonzero := g.h_eta_pos_4
    have h_beta_le_theta : g.β ≤ Q.E.theta_automorphic_forms.scaled_power_matrix := Q.E.theta_automorphic_forms.beta_le_complexity
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have h_rho_ge_one_2 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := one_le_pow₀ hP1
    have h_one_le_pow_4 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := one_le_pow₀ hP1
    have h_rho_nonneg : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := by linarith
    have h_nonneg_18 : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := by linarith
    have h_d0_property : 0 < Real.exp (-g.η) := Real.exp_pos _
    have not_bounded_algebraic_dep : Real.exp (-g.η) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    have h_lo_nonneg_2 : 0 ≤ Q.E.lo := by linarith [Q.E.lower_endpoint_bound]
    have h_ratio_nonneg : 0 ≤ Q.E.hi := h_lo_nonneg_2.trans Q.E.lo_le
    have h_lo_le_p : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo ≤ g.β * Q.combined_structural_conditions_analytic_coordinate_subalgebra :=
      (mul_le_mul_of_nonneg_left Q.E.lo_le h_nonneg_18).trans Q.height_product_bound_2.2
    have hZT : Q.combined_structural_conditions_analytic_coordinate_subalgebra ≤ sc.T ^ 2 := by
      refine Q.h_sc_le_threshold.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    obtain ⟨θ, h_continuous_theta⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = Real.exp (-g.η) := ⟨⟨_, h_d0_property.le⟩, rfl⟩
    obtain ⟨h_beta_nnreal, h_beta_bound_12⟩ : ∃ b : ℝ≥0, (b : ℝ) = g.β := ⟨⟨_, beta_ne_zero.le⟩, rfl⟩
    obtain ⟨epsilon_bound_lo, hloc⟩ : ∃ l : ℝ≥0, (l : ℝ) = Q.E.lo := ⟨⟨_, h_lo_nonneg_2⟩, rfl⟩
    have h_theta_le_bound_2 : θ < 1 := by rw [← NNReal.coe_lt_coe, h_continuous_theta, NNReal.coe_one]; exact not_bounded_algebraic_dep
    have h_siegel_exists : 0 < θ := by rw [← NNReal.coe_pos, h_continuous_theta]; exact h_d0_property
    have h_fderiv_bound : (0 : ℝ≥0) < 1 - θ := tsub_pos_of_lt h_theta_le_bound_2
    obtain ⟨t, htd⟩ : ∃ t : ℝ≥0, t = θ * ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) * epsilon_bound_lo) := ⟨_, rfl⟩
    have htc : (t : ℝ) = Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo) := by
      rw [htd, NNReal.coe_mul, NNReal.coe_mul, h_continuous_theta, hloc]
      norm_cast
    obtain ⟨ε, h_coeff_zero_2⟩ : ∃ e : ℝ≥0, e = (1 - θ) * h_beta_nnreal := ⟨_, rfl⟩
    have h_epsilon_bound : (ε : ℝ) = (1 - Real.exp (-g.η)) * g.β := by
      rw [h_coeff_zero_2, NNReal.coe_mul, NNReal.coe_sub h_theta_le_bound_2.le, NNReal.coe_one, h_continuous_theta, h_beta_bound_12]
    have hε0 : 0 < ε := by
      rw [h_coeff_zero_2]; exact mul_pos h_fderiv_bound (by rw [← NNReal.coe_pos, h_beta_bound_12]; exact beta_ne_zero)
    have h_norm_product_lt_one : ε / (1 - θ) = h_beta_nnreal := by rw [h_coeff_zero_2, mul_div_cancel_left₀ _ h_fderiv_bound.ne']
    have h_good_limit_3 : (t : ℝ) ≤ g.β * Q.combined_structural_conditions_analytic_coordinate_subalgebra := by
      rw [htc]
      exact (mul_le_of_le_one_left (mul_nonneg h_nonneg_18 h_lo_nonneg_2) not_bounded_algebraic_dep.le).trans h_lo_le_p
    obtain ⟨V₁, hV₁, combined_to_right_projection, sigma_two⟩ := Q.witt_congruence_pair Q.v₁
    rw [← Q.term_yvutsn] at combined_to_right_projection
    have hOr : ∀ q, 2 * field_degree_bound_field_galois_approximation sc g ≤ q → S.res.integrated Q.E.cur.D.mk_step_function_data OnePoint.infty q ≤ Q.E.residual_bound_expression Q.lattice_height_bound :=
      fun q hq => lattice_search_data.bounded_by_error_expr (D := Q.E) Q.v₁ V₁ hV₁ combined_to_right_projection (Q.us Q.v₁) sigma_two Q.lattice_height_bound hθ₀ Q.h_inner_product_bound q hq
    have transition_matrix_existence : (0 : ℝ) ≤ Q.E.cur.k := Nat.cast_nonneg _
    have h_sup_nonneg : 0 < Q.E.theta_automorphic_forms.scaled_power_matrix := by linarith
    have h_or_nonneg : 0 ≤ Q.E.residual_bound_expression Q.lattice_height_bound := by
      unfold lattice_search_data.residual_bound_expression
      have : 0 ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
      positivity
    have cast_expansion_eq : 0 ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
    have h_t_le_sq : 0 ≤ sc.T ^ (-20 : ℤ) := zpow_nonneg (by linarith) _
    obtain ⟨tau_f_in_valuation_ring, equiv_left_ne_zero⟩ : ∃ o : ℝ, o = ((p.1.P : ℕ) : ℝ) ^ Q.b' * (Q.E.lo * Q.lattice_height_bound + 20 * g.β * sc.T ^ (-20 : ℤ) +
        Q.E.residual_bound_expression Q.lattice_height_bound / (Q.E.cur.k * Q.E.theta_automorphic_forms.scaled_power_matrix)) + g.β * (norm_from_origin (S.residual_map Q.u') + 1) * sc.T ^ (-8 : ℤ) +
        g.β * Q.E.residual_bound_expression Q.lattice_height_bound / (Q.E.cur.k * Q.E.theta_automorphic_forms.scaled_power_matrix ^ 2) := ⟨_, rfl⟩
    have valuation_bound_nonneg : 0 ≤ Q.E.residual_bound_expression Q.lattice_height_bound / (Q.E.cur.k * Q.E.theta_automorphic_forms.scaled_power_matrix) := by positivity
    have h_nonneg_21 : 0 ≤ g.β * Q.E.residual_bound_expression Q.lattice_height_bound / (Q.E.cur.k * Q.E.theta_automorphic_forms.scaled_power_matrix ^ 2) := by positivity
    have beta_norm_bound_2 : 0 ≤ g.β * (norm_from_origin (S.residual_map Q.u') + 1) * sc.T ^ (-8 : ℤ) := by
      have := norm_nonneg_normed_cone_structure_3 (S.residual_map Q.u'); positivity
    have h_nonneg_product_22 : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' * (Q.E.lo * Q.lattice_height_bound + 20 * g.β * sc.T ^ (-20 : ℤ) +
        Q.E.residual_bound_expression Q.lattice_height_bound / (Q.E.cur.k * Q.E.theta_automorphic_forms.scaled_power_matrix)) := by positivity
    have hY : Q.E.field_access Q.E.Y = Q.D.field_access Q.D.Y := by simp only [lattice_search_data.field_access, Q.Y_apply]
    have order_k_property : Q.E.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
    have d_def_2 : Q.D.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
    have h_tolerance_eq : Q.E.tolerance_epsilon = 4 * sc.T ^ (-9 : ℤ) := rfl
    have tolerance_epsilon_val : Q.D.tolerance_epsilon = 4 * sc.T ^ (-9 : ℤ) := rfl
    have structure_equiv : Q.iterate_E_from_E = (martingale_type_via_monotone_linear_growth.up_one_order_equiv (Λ := prime_field_construction p.1.P) (M := S.R))^[Q.b'] Q.E.def_height_bounds_and_constructions_2 := rfl
    have h_boundedness : Q.iterate_D_from_D = (martingale_type_via_monotone_linear_growth.up_one_order_equiv (Λ := prime_field_construction p.1.P) (M := S.R))^[Q.b] Q.D.def_height_bounds_and_constructions_2 := rfl
    have hg1 : (t : ℝ) * (Q.E.base_sum_none + Q.lattice_height_bound) / θ - tau_f_in_valuation_ring ≤
        martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (θ⁻¹ • (t • Q.D.field_access Q.D.Y)) Q.iterate_E_from_E := by
      have hs : θ⁻¹ • (t • Q.D.field_access Q.D.Y) = ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) * epsilon_bound_lo) • Q.D.field_access Q.D.Y := by
        rw [smul_smul, htd, inv_mul_cancel_left₀ h_siegel_exists.ne']
      have kernel_nonzero_2 : ((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0)) ≠ 0 := by
        have := p.1.P.2.pos
        positivity
      rw [hs, structure_equiv, additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.frame_value_subtraction, additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.up_map_fixes_infinity,
        mul_div_cancel_left₀ _ kernel_nonzero_2]
      have ideal_restriction_norm_bound := lattice_search_data.scaled_residual_lower_bound (D := Q.E) hOr epsilon_bound_lo hloc.le
      rw [hY, hloc, order_k_property] at ideal_restriction_norm_bound
      have e1 : (t : ℝ) * (Q.E.base_sum_none + Q.lattice_height_bound) / θ =
          ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.lo * (Q.E.base_sum_none + Q.lattice_height_bound) := by
        rw [div_eq_iff (by rw [h_continuous_theta]; exact h_d0_property.ne'), htc, h_continuous_theta]
        ring
      rw [e1]
      have := mul_le_mul_of_nonneg_left ideal_restriction_norm_bound h_nonneg_18
      linarith [equiv_left_ne_zero, h_nonneg_21, beta_norm_bound_2]
    have hg2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * norm_from_origin (S.residual_map Q.u') ^ 2 - tau_f_in_valuation_ring ≤
        martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty ((ε / (1 - θ)) • S.residual_map Q.u') Q.iterate_E_from_E := by
      rw [h_norm_product_lt_one, h_beta_bound_12, structure_equiv, additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.frame_value_subtraction, additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.up_map_fixes_infinity]
      have h_scaling_factor : ((h_beta_nnreal / (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) = g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' := by
        rw [NNReal.coe_div, h_beta_bound_12]
        norm_cast
      have h_result_3 : ((h_beta_nnreal / (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) ≤ Q.E.theta_automorphic_forms.scaled_power_matrix := by
        rw [h_scaling_factor]
        exact (div_le_self beta_ne_zero.le h_one_le_pow_4).trans h_beta_le_theta
      have box_extension_bound := lattice_search_data.quadratic_scaled_residual_bound (D := Q.E) hOr Q.u' Q.swapped_valuation_cond _ h_result_3
      rw [h_scaling_factor] at box_extension_bound
      have hinv : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (((p.1.P : ℕ) : ℝ) ^ Q.b')⁻¹ = 1 :=
        mul_inv_cancel₀ (by linarith)
      have e2 : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * norm_from_origin (S.residual_map Q.u') ^ 2 -
          g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * (norm_from_origin (S.residual_map Q.u') + 1) * sc.T ^ (-8 : ℤ) -
          g.β / ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.residual_bound_expression Q.lattice_height_bound / (Q.E.cur.k * Q.E.theta_automorphic_forms.scaled_power_matrix ^ 2)) =
          g.β * norm_from_origin (S.residual_map Q.u') ^ 2 - g.β * (norm_from_origin (S.residual_map Q.u') + 1) * sc.T ^ (-8 : ℤ) -
            g.β * Q.E.residual_bound_expression Q.lattice_height_bound / (Q.E.cur.k * Q.E.theta_automorphic_forms.scaled_power_matrix ^ 2) := by
        calc _ = (((p.1.P : ℕ) : ℝ) ^ Q.b' * (((p.1.P : ℕ) : ℝ) ^ Q.b')⁻¹) * (g.β * norm_from_origin (S.residual_map Q.u') ^ 2 -
              g.β * (norm_from_origin (S.residual_map Q.u') + 1) * sc.T ^ (-8 : ℤ) -
              g.β * Q.E.residual_bound_expression Q.lattice_height_bound / (Q.E.cur.k * Q.E.theta_automorphic_forms.scaled_power_matrix ^ 2)) := by ring
          _ = _ := by rw [hinv, one_mul]
      have := mul_le_mul_of_nonneg_left box_extension_bound h_nonneg_18
      rw [e2] at this
      linarith
    have hg3 : inner_product_form (t • Q.D.field_access Q.D.Y) (S.residual_map Q.u') ≤ (t : ℝ) * (Q.E.base_sum_none + Q.lattice_height_bound) := by
      have pair_weight_measure_pos : inner_product_form (Q.D.field_access Q.D.Y) (S.residual_map Q.u') ≤ Q.E.base_sum_none + Q.lattice_height_bound := by
        rw [inner_symm_normed_cone_structure]
        exact ((S.map_preserves_kernel_and_addition Q.surj_onto_kernel Q.field_surj_onto_2 Q.h_orthogonal_9 Q.h_orthogonal_levels_2).2.1).trans_le Q.h_inner_product_bound_4
      rw [inner_smul_left_nnreal]
      exact mul_le_mul_of_nonneg_left pair_weight_measure_pos (NNReal.coe_nonneg t)
    have h_g4_le_a : dist (Q.iterate_E_from_E.support_pair OnePoint.infty) (S.residual_map Q.u') ≤
        Q.E.tolerance_epsilon + √(2 * Q.E.residual_bound_expression Q.lattice_height_bound / Q.E.cur.k) / Q.E.theta_automorphic_forms.scaled_power_matrix := by
      rw [structure_equiv, additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.support_pair, additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.up_map_fixes_infinity]
      exact lattice_search_data.dist_bound_with_sqrt_error (D := Q.E) hOr Q.u' Q.swapped_valuation_cond
    have cl_plus_aj_bound := additive_combinatorics_sieve.Field.main_existence_theorem.defect_term _ OnePoint.infty θ ε h_siegel_exists h_theta_le_bound_2 hε0 hg1 hg2 hg3 h_g4_le_a
    have orthogonal_pair_4 := S.map_preserves_pairing_lattice_pairing_reduction Q.surj_onto_kernel Q.field_surj_onto_2 Q.h_orthogonal_9
    have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (t • Q.D.field_access Q.D.Y) (t • S.residual_map Q.param_b_n_k_product) := orthogonal_pair_4.smul t
    have hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (t • Q.D.field_access Q.D.Y) (t • S.residual_map Q.param_b_n_k_product) (S.residual_map Q.u') :=
      step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.mirror_smul_pair orthogonal_pair_4 (S.map_preserves_kernel_and_addition Q.surj_onto_kernel Q.field_surj_onto_2 Q.h_orthogonal_9 Q.h_orthogonal_levels_2).1 t
    have hζ : norm_from_origin Q.iterate_E_from_E ^ 2 ≤ norm_from_origin (S.residual_map Q.u') ^ 2 + (norm_from_origin (S.residual_map Q.u') + 1) * sc.T ^ (-8 : ℤ) := by
      rw [h_geometric_sum_eq_p]; exact n_le_e
    obtain ⟨t₂, ht₂⟩ : ∃ x : ℝ≥0, x = t / (((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0) := ⟨_, rfl⟩
    have h_mem_sunion : (t₂ : ℝ) = t / ((p.1.P : ℕ) : ℝ) ^ Q.b := by
      rw [ht₂, NNReal.coe_div]
      norm_cast
    have h_last_2 : Q.D.hi ≤ t₂ := by
      rw [h_mem_sunion, le_div_iff₀ (by linarith), mul_comm, htc]
      exact ha
    have witness_basis : (1 : ℝ) ≤ t₂ := one_le_exp_beta.trans (Q.D.lower_endpoint_bound.trans (Q.D.lo_le.trans h_last_2))
    have hT₂ : (t₂ : ℝ) ≤ g.β * sc.T ^ 2 := by
      rw [h_mem_sunion]
      exact (div_le_self (NNReal.coe_nonneg t) h_rho_ge_one_2).trans
        (h_good_limit_3.trans (mul_le_mul_of_nonneg_left hZT beta_ne_zero.le))
    have h_graded_ring_cond : ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.def_height_bounds_and_constructions_5 - Q.D.o) ≤
        martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty (t • Q.D.field_access Q.D.Y) Q.iterate_D_from_D - Q.iterate_D_from_D.sup_value := by
      rw [Q.pull_ratio_invariant.1, h_boundedness, additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.frame_value_subtraction, additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.up_map_fixes_infinity, ← ht₂]
      have hinf := lattice_search_data.t_minus_o_le_height_diff (D := Q.D) t₂ (by rw [← NNReal.coe_le_coe, NNReal.coe_one]; exact witness_basis)
        h_last_2 hT₂
      have := mul_le_mul_of_nonneg_left hinf h_rho_nonneg
      linarith
    obtain ⟨s₀, hs₀, -⟩ := Q.exists_lift_matching_D_and_E Q.D.c₀
    have last_component_7 : dist (Q.iterate_D_from_D.support_pair (s₀ : OnePoint (algebraic_closure_zmod p.1.P))) (S.residual_map (Q.xs Q.D.c₀)) ≤ Q.D.tolerance_epsilon := by
      rw [h_boundedness, additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_frobenius_lift_properties.support_pair, hs₀]
      exact lattice_search_data.distance_bound_via_v (D := Q.D) (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hlh Q.D.c₀ rfl V₀ v_bound_2 hpr _ pred_trace
    have hβ' : -((t : ℝ) * (Q.D.def_height_bounds_and_constructions_5 + Q.lattice_height_bound)) ≤ inner_product_form (S.residual_map (Q.xs Q.D.c₀)) (t • S.residual_map Q.param_b_n_k_product) := by
      have hkx := S.map_preserves_kernel_and_addition Q.surj_onto_kernel Q.field_surj_onto_2 Q.h_orthogonal_9 Q.is_orthogonal_all_levels
      have hsum := (step_function_structure_entropy_decomposition_determinant.dual_step_coupling_integrals.step_partition_characterization orthogonal_pair_4 (S.residual_map (Q.xs Q.D.c₀))).mp hkx.1
      have h2 : -(Q.D.def_height_bounds_and_constructions_5 + Q.lattice_height_bound) ≤ inner_product_form (S.residual_map (Q.xs Q.D.c₀)) (S.residual_map Q.param_b_n_k_product) := by
        have := hkx.2.1
        have := Q.inner_prod_bound_3
        linarith
      rw [inner_smul_right_normed_cone_structure]
      have h3 := mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg t)
      linarith [show (t : ℝ) * -(Q.D.def_height_bounds_and_constructions_5 + Q.lattice_height_bound) = -((t : ℝ) * (Q.D.def_height_bounds_and_constructions_5 + Q.lattice_height_bound)) by ring]
    rw [sub_sub] at cl_plus_aj_bound
    have theta_series_eq : (ε : ℝ) * inner_product_form Q.iterate_E_from_E Q.iterate_D_from_D ≤ ε * inner_product_form (S.residual_map (Q.xs Q.D.c₀)) (S.residual_map Q.u') +
        (t : ℝ) * (Q.D.def_height_bounds_and_constructions_5 + Q.lattice_height_bound) - ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.def_height_bounds_and_constructions_5 - Q.D.o) +
        4 * sc.T ^ (-9 : ℤ) * (norm_from_origin (t • Q.D.field_access Q.D.Y) + ε * norm_from_origin (S.residual_map Q.u')) +
        norm_from_origin Q.iterate_D_from_D * √((ε : ℝ) ^ 2 * ((norm_from_origin (S.residual_map Q.u') + 1) * sc.T ^ (-8 : ℤ)) +
          2 * ε * (tau_f_in_valuation_ring + norm_from_origin (t • Q.D.field_access Q.D.Y) *
            (4 * sc.T ^ (-9 : ℤ) + √(2 * Q.E.residual_bound_expression Q.lattice_height_bound / Q.E.cur.k) / Q.E.theta_automorphic_forms.scaled_power_matrix))) :=
      additive_combinatorics_sieve.Field.main_existence_theorem.swap _ OnePoint.infty (s₀ : OnePoint (algebraic_closure_zmod p.1.P)) ε h_le_two_s_minus_t hk cl_plus_aj_bound hζ
        Q.both_iterates_satisfy_property.1 h_graded_ring_cond last_component_7 hβ'
    rw [norm_smul_nnreal] at theta_series_eq
    have norm_eq_def_height : norm_from_origin Q.iterate_D_from_D = norm_from_origin Q.D.def_height_bounds_and_constructions_2 := h_adic_bounded
    have h_minimal_norm_2 : norm_from_origin Q.iterate_D_from_D ≤ 2 * Q.combined_structural_conditions_analytic_coordinate_subalgebra := by rw [norm_eq_def_height]; exact h_ba_xi_le_one
    have log_lead_exists : norm_from_origin (Q.D.field_access Q.D.Y) ^ 2 ≤ Q.combined_structural_conditions_analytic_coordinate_subalgebra := Q.F_d_equals_f0.2
    have hnum := exponential_inequality_estimates.main_inequality_estimate_exponential_inequality_estimates (Or := Q.E.residual_bound_expression Q.lattice_height_bound) (k := (Q.E.cur.k : ℝ)) (t := (t : ℝ))
      beta_ne_zero h_beta_le_theta h_combined_conditions hT hθ₀ hX1 h_cc_nonzero g.eta_bound_7 Q.eta_bound_6 (NNReal.coe_nonneg t) h_good_limit_3 h_rho_nonneg Q.pow_le.1 h_nonneg_18
      Q.pow_le.2 h_lo_nonneg_2 (by linarith [h_lo_le_p]) h_ratio_nonneg Q.times_exp_le_beta_T_sq.2 transition_matrix_existence rfl (norm_nonneg_normed_cone_structure_3 _) hny (norm_nonneg_normed_cone_structure_3 _) log_lead_exists
      (norm_nonneg_normed_cone_structure_3 _) h_minimal_norm_2 h_epsilon_bound equiv_left_ne_zero
    have h_bound_65 : ((p.1.P : ℕ) : ℝ) ^ Q.b * ((t₂ : ℝ) * Q.D.def_height_bounds_and_constructions_5 - Q.D.o) =
        (t : ℝ) * Q.D.def_height_bounds_and_constructions_5 - ((p.1.P : ℕ) : ℝ) ^ Q.b * (20 * g.β * sc.T ^ (-20 : ℤ)) := by
      rw [h_mem_sunion, d_def_2, mul_sub, ← mul_assoc, mul_div_cancel₀ _ (by linarith)]
    have hfin : (ε : ℝ) * inner_product_form Q.iterate_E_from_E Q.iterate_D_from_D ≤
        ε * (inner_product_form (S.residual_map (Q.xs Q.D.c₀)) (S.residual_map Q.u') + 100 * Q.combined_structural_conditions_analytic_coordinate_subalgebra ^ 6 * (Q.lattice_height_bound + sc.T⁻¹) ^ ((1 : ℝ) / 8)) := by
      rw [h_bound_65] at theta_series_eq
      linarith
    have h2 := le_of_mul_le_mul_left hfin (by exact_mod_cast hε0)
    rw [inner_symm_normed_cone_structure]
    exact h2

end spectral_character_approximation.lattice_approximation_and_height_bounds
