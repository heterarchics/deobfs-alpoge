module
public import Proofs.diophantine_approximation_frame
public import Proofs.power_decay_inequality
public import Proofs.quadratic_form_increment
public import Proofs.swap_inequality_bound
public import Proofs.residual_pairing_preservation
public import Proofs.real_power_inequality_bounds
public import Proofs.analytic_complex_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace field_house_discriminant_bounds

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {algebraic_closure_Q_in_C : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {C : Type} [Fintype C] [DecidableEq C] {p : transcendental_witness L}
  (S : main_structure_main_existence_theorem w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p)

theorem house_log_bound_field_house_discriminant_bounds (v : C) :
    Real.log (1 + NumberField.house ((S.D.ul v : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
  real_power_inequalities_2.log_one_plus_h_le_T_sq_real_power_inequalities (by rw [S.T_eq]; exact real_power_inequalities_2.sc_T_lower_bound S.h_lower_bound_17) (NumberField.house_nonneg _)
    (S.D.abs_le_mul_height_one v)

theorem discriminant_squared_bound : p_adic_norm_formula S.D.def_height_bounds_and_constructions_2 ^ 2 ≤ S.base_x_squared + S.r_val ^ (-200 : ℤ) := by
  obtain ⟨V₀, v_bound, hpr, pred_trace⟩ := S.witt_congruence S.D.c₀
  have h1 := S.D.height_squared_inequality (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (house_log_bound_field_house_discriminant_bounds S S.D.c₀) V₀ v_bound hpr _ pred_trace
  have h2 := real_power_inequalities_2.bound_x_plus_one_times_pow S.h_lower_bound_17 (norm_nonneg_normed_cone_structure_3 _) S.squared_eval_bound_valuation_bounds_existence_2
  rw [S.T_eq] at h1
  simp only [main_structure_main_existence_theorem.base_x_squared, main_structure_main_existence_theorem.Φ]
  linarith

end field_house_discriminant_bounds

namespace main_structure_main_existence_theorem

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {algebraic_closure_Q_in_C : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {C : Type} [Fintype C] [DecidableEq C] {p : transcendental_witness L}
  (S : main_structure_main_existence_theorem w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p)

theorem diophantine_approximation_bound_diophantine_approximation_estimates (hτ : S.E.signed_divisors.τ = S.D.signed_divisors.τ) (shifted_family HI : ℝ≥0) (effective_transfer_hyp : (shifted_family : ℝ) ≤ S.D.lo)
    (shifted_family_bound : (shifted_family : ℝ) ≤ g.β * S.r_val ^ 2) (h_one_le_hi : 1 ≤ HI) (h_hi_le_hi_2 : S.D.hi ≤ HI)
    (h_hi_le_beta_t2 : (HI : ℝ) ≤ g.β * sc.T ^ 2) :
    S.good_zeta_condition S.D.def_height_bounds_and_constructions_2 shifted_family HI S.D.extended_sum_with_sigma S.D.def_height_bounds_and_constructions_5 := by
  have hβ := g.beta_pos_x
  have hT := S.h_lower_bound_17
  have valuation_subring_integral : 0 < S.r_val := by linarith
  have existence_special_eigenvector : ∀ v, S.E.scaled_y0 v = S.D.scaled_y0 v := by
    intro v; simp only [field_construction_data_main_existence_theorem_3.scaled_y0, hτ, S.term_mpxtrk]
  have maps_to_approx : ∀ v, S.E.def_height_bounds_and_constructions_4 v = S.D.def_height_bounds_and_constructions_4 v := by
    intro v; simp only [field_construction_data_main_existence_theorem_3.def_height_bounds_and_constructions_4, S.X_eq, S.term_mpxtrk, S.Y_apply]
  have ho : S.D.o ≤ S.epsilon_param := by
    simp only [field_construction_data_main_existence_theorem_3.o, main_structure_main_existence_theorem.epsilon_param]; rw [S.T_eq]; exact real_power_inequalities_2.bound_20beta_times_pow hT hβ.le
  have h_o_nonneg : 0 ≤ S.D.o := by simp only [field_construction_data_main_existence_theorem_3.o]; have := sc.T; positivity
  unfold main_structure_main_existence_theorem.good_zeta_condition
  refine ⟨S.D.property_2, field_house_discriminant_bounds.discriminant_squared_bound S, ?_, ?_, ?_, ?_⟩
  · have h1 := S.D.lower_bound_scaled_distance HI h_one_le_hi h_hi_le_hi_2 h_hi_le_beta_t2
    rw [S.Y_apply]
    refine le_trans ?_ h1
    linarith
  · intro v
    have h1 := S.D.height_lower_bound_finite_v v shifted_family effective_transfer_hyp
    rw [existence_special_eigenvector v, maps_to_approx v, S.theta_level_eq]
    refine le_trans ?_ h1
    linarith
  · intro v
    obtain ⟨V₀, v_bound, hpr, pred_trace⟩ := S.witt_congruence v
    have h_local_choice : ((S.δ * shifted_family : ℝ≥0) : ℝ) = S.r_val ^ (-40 : ℤ) * shifted_family := by
      simp only [main_structure_main_existence_theorem.δ, NNReal.coe_mul, Real.coe_toNNReal _ (zpow_nonneg valuation_subring_integral.le _)]
    have nonvanishing_rep : ((S.δ * shifted_family : ℝ≥0) : ℝ) ≤ g.β := by
      rw [h_local_choice]; exact real_power_inequalities_2.bound_pow_neg40_times_y_le_beta hT hβ.le shifted_family.2 shifted_family_bound
    have h_delta_bound_7 : ((S.δ * shifted_family : ℝ≥0) : ℝ) ≤ S.D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := by rw [S.consistency_eq_beta]; exact nonvanishing_rep
    have h1 := S.D.height_inequality_scaled (S.D.ul v) (S.D.off v) (field_house_discriminant_bounds.house_log_bound_field_house_discriminant_bounds S v) v rfl V₀ v_bound hpr _ pred_trace (S.δ * shifted_family) h_delta_bound_7
    rw [existence_special_eigenvector v]
    refine le_trans ?_ h1
    rw [S.eval_eq_at_base_valuation_bounds_existence_2 v, S.T_eq]
    have h2 := real_power_inequalities_2.bound_t_x_plus_one_times_pow hT (NNReal.coe_nonneg _) nonvanishing_rep (norm_nonneg_normed_cone_structure_3 _) S.squared_eval_bound_valuation_bounds_existence_2
    simp only [main_structure_main_existence_theorem.base_x_squared, main_structure_main_existence_theorem.Φ, main_structure_main_existence_theorem.epsilon_param]
    linarith
  · have h1 := S.D.height_lower_bound_via_basis S.B S.hB
    have h_hi_nonneg : (0 : ℝ) ≤ HI := HI.2
    have hpos : 0 < g.β * sc.T ^ 2 := by
      have : 0 < sc.T := by rw [S.T_eq]; positivity
      positivity
    have h2 : (HI : ℝ) * (S.D.o / (g.β * sc.T ^ 2)) ≤ S.D.o := by
      calc (HI : ℝ) * (S.D.o / (g.β * sc.T ^ 2)) ≤ (g.β * sc.T ^ 2) * (S.D.o / (g.β * sc.T ^ 2)) :=
            mul_le_mul_of_nonneg_right h_hi_le_beta_t2 (div_nonneg h_o_nonneg hpos.le)
        _ = S.D.o := by rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hpos.ne'
    have h3 := mul_le_mul_of_nonneg_left h1 h_hi_nonneg
    linarith

set_option maxHeartbeats 800000 in
theorem exponential_sum_inequality (hτ : S.E.signed_divisors.τ = S.D.signed_divisors.τ) (hη : S.r_val⁻¹ ≤ g.η) (eta_le_one_2 : g.η ≤ 1)
    (hθ : S.D.hi ≤ Real.exp (-g.η) * S.E.lo) (h_theta_le_bound : 1 ≤ Real.exp (-g.η) * S.E.lo)
    (h_exists_27 : S.E.lo ≤ g.β * S.r_val ^ 3) :
    fin_sum_inclusion S.E.def_height_bounds_and_constructions_2 S.D.def_height_bounds_and_constructions_2 ≤ fin_sum_inclusion (S.Φ S.D.c₀) (w.field_map p S.u') + S.r_val ^ (-31 : ℤ) := by
  have hβ := g.beta_pos_x
  have hT := S.h_lower_bound_17
  have valuation_subring_integral : 0 < S.r_val := by linarith
  have h_cc_nonzero : 0 < g.η := lt_of_lt_of_le (inv_pos.mpr valuation_subring_integral) hη
  have h_lo_nonneg_2 : 0 ≤ S.E.lo := le_trans hβ.le S.E.lower_endpoint_bound
  have h_d0_property : 0 < Real.exp (-g.η) := Real.exp_pos _
  have not_bounded_algebraic_dep : Real.exp (-g.η) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith)
    rwa [Real.exp_zero] at h
  obtain ⟨θ, h_continuous_theta⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = Real.exp (-g.η) := ⟨⟨_, h_d0_property.le⟩, rfl⟩
  obtain ⟨epsilon_bound_lo, hloc⟩ : ∃ l : ℝ≥0, (l : ℝ) = S.E.lo := ⟨⟨_, h_lo_nonneg_2⟩, rfl⟩
  obtain ⟨h_beta_nnreal, h_beta_bound_3⟩ : ∃ b : ℝ≥0, (b : ℝ) = g.β := ⟨⟨_, hβ.le⟩, rfl⟩
  have h_siegel_exists : 0 < θ := by rw [← NNReal.coe_pos, h_continuous_theta]; exact h_d0_property
  have h_theta_lt_one : θ < 1 := by rw [← NNReal.coe_lt_coe, h_continuous_theta, NNReal.coe_one]; exact not_bounded_algebraic_dep
  have h_fderiv_bound : (0 : ℝ≥0) < 1 - θ := tsub_pos_of_lt h_theta_lt_one
  have h_beta_pos_2 : 0 < h_beta_nnreal := by rw [← NNReal.coe_pos, h_beta_bound_3]; exact hβ
  obtain ⟨t, htd⟩ : ∃ t : ℝ≥0, t = θ * epsilon_bound_lo := ⟨_, rfl⟩
  obtain ⟨ε, h_coeff_zero_8⟩ : ∃ ε : ℝ≥0, ε = (1 - θ) * h_beta_nnreal := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [h_coeff_zero_8]; exact mul_pos h_fderiv_bound h_beta_pos_2
  have hc : ε / (1 - θ) = h_beta_nnreal := by rw [h_coeff_zero_8, mul_div_cancel_left₀ _ h_fderiv_bound.ne']
  have h_epsilon_bound_2 : (ε : ℝ) = (1 - Real.exp (-g.η)) * g.β := by
    rw [h_coeff_zero_8, NNReal.coe_mul, NNReal.coe_sub h_theta_lt_one.le, NNReal.coe_one, h_continuous_theta, h_beta_bound_3]
  have htc : (t : ℝ) = Real.exp (-g.η) * S.E.lo := by rw [htd, NNReal.coe_mul, h_continuous_theta, hloc]
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := t.2
  have t_le_lower_bound : (t : ℝ) ≤ S.E.lo := by rw [htc]; nlinarith
  have htT : (t : ℝ) ≤ g.β * S.r_val ^ 3 := t_le_lower_bound.trans h_exists_27
  have implies_chain_step : g.β * S.r_val ^ 3 ≤ g.β * sc.T ^ 2 := by
    rw [S.T_eq, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hβ.le
  obtain ⟨F, h_exists_f⟩ : ∃ F, F = S.D.is_eisenstein_conjugate S.D.Y := ⟨_, rfl⟩
  obtain ⟨y, h_directed⟩ : ∃ y, y = w.field_map p S.u' := ⟨_, rfl⟩
  have hEF : S.E.is_eisenstein_conjugate S.E.Y = F := by rw [h_exists_f, S.Y_apply]
  have hOr := S.height_bound_for_large_conductor
  obtain ⟨Or, witness_exists_2⟩ : ∃ Or, Or = S.E.error_bound_expression_height_bounds_and_constructions (6 * S.E.tolerance_epsilon * √sc.T) := ⟨_, rfl⟩
  rw [← witness_exists_2] at hOr
  have transition_matrix_existence : (0 : ℝ) ≤ S.E.cur.k := Nat.cast_nonneg _
  have h_key_result_3 := S.E.signed_divisors.beta_le_complexity
  have h_sup_nonneg : 0 < S.E.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := lt_of_lt_of_le hβ h_key_result_3
  have sc_t_pos : 0 < sc.T := by rw [S.T_eq]; positivity
  have h_or_nonneg : 0 ≤ Or := by
    rw [witness_exists_2]; simp only [field_construction_data_main_existence_theorem_3.error_bound_expression_height_bounds_and_constructions, field_construction_data_main_existence_theorem_3.tolerance_epsilon]; positivity
  have h_special_eigvec_2 := S.delta_mul_preserves_relation_2
  have hny := norm_nonneg_normed_cone_structure_3 y
  have order_k_property : S.E.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
  have h_tolerance_eq : S.E.tolerance_epsilon = 4 * sc.T ^ (-9 : ℤ) := rfl
  have tolerance_epsilon_val : S.D.tolerance_epsilon = 4 * sc.T ^ (-9 : ℤ) := rfl
  obtain ⟨h_coeff_bound_5, h_inv_le_o⟩ : ∃ h_coeff_bound_5 : ℝ, h_coeff_bound_5 = 20 * g.β * sc.T ^ (-20 : ℤ) + Or / (S.E.cur.k * S.E.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) +
      S.E.lo * S.delta_mul_preserves_relation + g.β * (p_adic_norm_formula y + 1) * sc.T ^ (-8 : ℤ) + g.β * Or / (S.E.cur.k * S.E.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function ^ 2) := ⟨_, rfl⟩
  have diag_conjugator_low_eigenvalue := S.E.lower_bound_height_bounds_and_constructions hOr epsilon_bound_lo hloc.le
  rw [hEF] at diag_conjugator_low_eigenvalue
  have aeval_scaling_homogeneous_norm_and_integral_dependence : θ⁻¹ • (t • F) = epsilon_bound_lo • F := by rw [smul_smul, htd, inv_mul_cancel_left₀ h_siegel_exists.ne']
  have hg1 : (t : ℝ) * (S.E.base_sum_none + S.delta_mul_preserves_relation) / θ - h_coeff_bound_5 ≤ martingale_type_via_monotone_linear_growth.derivation_image OnePoint.infty (θ⁻¹ • (t • F)) S.E.def_height_bounds_and_constructions_2 := by
    rw [aeval_scaling_homogeneous_norm_and_integral_dependence]
    refine le_trans ?_ diag_conjugator_low_eigenvalue
    have theta_ne_zero : (θ : ℝ) ≠ 0 := by rw [h_continuous_theta]; exact h_d0_property.ne'
    have e1 : (t : ℝ) * (S.E.base_sum_none + S.delta_mul_preserves_relation) / θ = epsilon_bound_lo * (S.E.base_sum_none + S.delta_mul_preserves_relation) := by
      rw [htd, NNReal.coe_mul]; field_simp
    rw [e1, hloc]
    have : 0 ≤ g.β * (p_adic_norm_formula y + 1) * sc.T ^ (-8 : ℤ) := by positivity
    have : 0 ≤ g.β * Or / (S.E.cur.k * S.E.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function ^ 2) := by positivity
    rw [h_inv_le_o, ← order_k_property]
    nlinarith
  have box_extension_bound := S.E.quadratic_form_bound_height_bounds_and_constructions hOr S.u' S.swapped_valuation_cond (ε / (1 - θ)) (by rw [hc, h_beta_bound_3]; exact h_key_result_3)
  rw [← h_directed] at box_extension_bound
  have hg2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * p_adic_norm_formula y ^ 2 - h_coeff_bound_5 ≤
      martingale_type_via_monotone_linear_growth.derivation_image OnePoint.infty ((ε / (1 - θ)) • y) S.E.def_height_bounds_and_constructions_2 := by
    refine le_trans ?_ box_extension_bound
    have hcc : ((ε / (1 - θ) : ℝ≥0) : ℝ) = g.β := by rw [hc, h_beta_bound_3]
    rw [hcc]
    have : 0 ≤ 20 * g.β * sc.T ^ (-20 : ℤ) := by positivity
    have : 0 ≤ Or / (S.E.cur.k * S.E.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) := by positivity
    have : 0 ≤ S.E.lo * S.delta_mul_preserves_relation := mul_nonneg h_lo_nonneg_2 h_special_eigvec_2
    rw [h_inv_le_o]
    linarith
  have hg3 : fin_sum_inclusion (t • F) y ≤ (t : ℝ) * (S.E.base_sum_none + S.delta_mul_preserves_relation) := by
    rw [inner_smul_left_nnreal, hermitian_trace_form_symmetric, h_directed, h_exists_f]
    exact mul_le_mul_of_nonneg_left S.bound_u_prime height_of_finite_family_nonneg
  have h_dist_bound_19 := S.E.dist_bound_with_sqrt_error hOr S.u' S.swapped_valuation_cond
  rw [← h_directed] at h_dist_bound_19
  have cl_plus_aj_bound := additive_combinatorics_sieve.Field.main_existence_theorem.power_param _ OnePoint.infty θ ε h_siegel_exists h_theta_lt_one hε0 hg1 hg2 hg3 h_dist_bound_19
  have h_f_eq : F = w.field_map p (S.sl3_matrix_instance.top w.W) := by
    rw [residual_preserves_top, h_exists_f]; exact S.h_sl3_instance.top.symm
  have orthogonal_pair_3 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (w.field_map p (S.sl3_matrix_instance.top w.W)) (w.field_map p (S.sl3_matrix_instance.neg_2 w.W)) := by
    have h := residual_preserves_pairing_of_scaled_components w.tomasking_structure p S.sl3_matrix_instance 1
    rwa [one_smul, one_smul] at h
  have h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (t • F) (t • w.field_map p (S.sl3_matrix_instance.neg_2 w.W)) := by
    rw [h_f_eq]; exact orthogonal_pair_3.smul t
  have hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (t • F) (t • w.field_map p (S.sl3_matrix_instance.neg_2 w.W)) y := by
    rw [h_f_eq, h_directed]; exact step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.mirror_smul_pair orthogonal_pair_3 S.is_orthogonal t
  have hζ := S.E.height_bound_under_swap S.u' S.swapped_valuation_cond
  rw [← h_directed] at hζ
  have h_graded_ring_cond := S.D.lower_bound_scaled_distance t (by rw [← NNReal.coe_le_coe, NNReal.coe_one, htc]; exact h_theta_le_bound)
    (by rw [htc]; exact hθ) (htT.trans implies_chain_step)
  rw [← h_exists_f] at h_graded_ring_cond
  obtain ⟨V₀, v_bound, hpr, pred_trace⟩ := S.witt_congruence S.D.c₀
  have last_component_5 := S.D.distance_bound_under_locality_conditions (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (field_house_discriminant_bounds.house_log_bound_field_house_discriminant_bounds S S.D.c₀) S.D.c₀ rfl V₀ v_bound hpr _ pred_trace
  have hβ' : -((t : ℝ) * (S.D.def_height_bounds_and_constructions_5 + S.delta_mul_preserves_relation)) ≤ fin_sum_inclusion (S.Φ S.D.c₀) (t • w.field_map p (S.sl3_matrix_instance.neg_2 w.W)) := by
    rw [inner_smul_right_normed_cone_structure]
    have h := mul_le_mul_of_nonneg_left S.negY height_of_finite_family_nonneg
    unfold main_structure_main_existence_theorem.Φ
    linarith
  rw [sub_sub] at cl_plus_aj_bound
  have theta_series_eq := additive_combinatorics_sieve.Field.main_existence_theorem.swap _ OnePoint.infty (S.D.scaled_y0 S.D.c₀) ε h_le_two_s_minus_t hk cl_plus_aj_bound hζ S.D.property_2 h_graded_ring_cond last_component_5 hβ'
  have hω : p_adic_norm_formula S.D.def_height_bounds_and_constructions_2 ^ 2 ≤ S.r_val ^ 6 + 1 := by
    have h1 := field_house_discriminant_bounds.discriminant_squared_bound S
    have h2 : S.r_val ^ (-200 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    have h3 : S.base_x_squared ≤ S.r_val ^ 6 := S.squared_eval_bound_valuation_bounds_existence_2
    linarith
  have h_m_le : g.β / (2 * S.r_val) ≤ ε := by rw [h_epsilon_bound_2]; exact exp_lower_bound_main_existence_theorem valuation_subring_integral hη eta_le_one_2 hβ.le
  have h_norm_product_lt_one : (ε : ℝ) ≤ g.β := by rw [h_epsilon_bound_2]; nlinarith
  have hnum := complex_analytic_bound_2.analytic_bound_complex (T := sc.T) (matrix_entrywise_analytic_analytic_matrix_implicit_function := S.E.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) (k := S.E.cur.k) (lo := S.E.lo) (delta_mul_preserves_relation := S.delta_mul_preserves_relation)
    (ny := p_adic_norm_formula y) (h_finite_place_log := p_adic_norm_formula F) (epsilon_param_2 := p_adic_norm_formula S.D.def_height_bounds_and_constructions_2) (Or := Or) hT S.T_eq hβ h_key_result_3 transition_matrix_existence
    (by rw [witness_exists_2]; rfl) h_m_le h_norm_product_lt_one height_of_finite_family_nonneg htT h_lo_nonneg_2 h_exists_27 h_special_eigvec_2 S.delta_mul_bound hny (by rw [h_directed]; exact S.squared_eval_u_prime_bound)
    (norm_nonneg_normed_cone_structure_3 _) (by rw [h_exists_f]; exact S.squared_measure_bound_Y) (norm_nonneg_normed_cone_structure_3 _) hω
  rw [norm_smul_nnreal] at theta_series_eq
  rw [← h_inv_le_o] at hnum
  rw [tolerance_epsilon_val, h_tolerance_eq] at theta_series_eq
  have h_sprime_prop : (ε : ℝ) * fin_sum_inclusion S.E.def_height_bounds_and_constructions_2 S.D.def_height_bounds_and_constructions_2 ≤ ε * fin_sum_inclusion (w.field_map p (S.xs S.D.c₀)) y + t * (S.D.def_height_bounds_and_constructions_5 + S.delta_mul_preserves_relation) -
      (t * S.D.def_height_bounds_and_constructions_5 - 20 * g.β * sc.T ^ (-20 : ℤ)) + 4 * sc.T ^ (-9 : ℤ) * (t * p_adic_norm_formula F + ε * p_adic_norm_formula y) +
      p_adic_norm_formula S.D.def_height_bounds_and_constructions_2 * √((ε : ℝ) ^ 2 * ((p_adic_norm_formula y + 1) * sc.T ^ (-8 : ℤ)) +
        2 * ε * (h_coeff_bound_5 + t * p_adic_norm_formula F * (4 * sc.T ^ (-9 : ℤ) + √(2 * Or / S.E.cur.k) / S.E.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function))) := theta_series_eq
  have hfin : (ε : ℝ) * fin_sum_inclusion S.E.def_height_bounds_and_constructions_2 S.D.def_height_bounds_and_constructions_2 ≤ ε * (fin_sum_inclusion (S.Φ S.D.c₀) y + S.r_val ^ (-31 : ℤ)) := by
    clear * - h_sprime_prop hnum
    unfold main_structure_main_existence_theorem.Φ
    linarith
  rw [← h_directed]
  exact le_of_mul_le_mul_left hfin (by exact_mod_cast hε0)

end main_structure_main_existence_theorem

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
