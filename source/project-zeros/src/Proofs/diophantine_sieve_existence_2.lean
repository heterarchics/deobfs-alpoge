module
public import Proofs.diophantine_sieve_data
public import Proofs.bounded_approximation_decay
public import Proofs.root_monotonicity_diophantine
public import Proofs.sieve_estimate_constants_2
public import Proofs.omega_constraint_construction
public import Proofs.sieve_zeta_extension
public import Proofs.zeta_function_bound
public import Proofs.approximation_transfer_2
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.free_lattice_independence
public import Proofs.admissible_function_sieve
public import Proofs.parameter_power_bounds
public import Proofs.ratio_correction_bounds
public import Proofs.real_analysis_inequality
public import Proofs.log_linear_inequality
public import Proofs.error_term_sqrt_bound
public import Proofs.error_power_bound_base

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

def threshold_bound_formula_diophantine_sieve_existence (mixed_convex_flow : ℕ) (matrix_growth_condition_closure C₁ C₂ C₃ C₄ : ℝ) : ℕ :=
  4 * (⌈|matrix_growth_condition_closure| + |C₁| + |C₂| + |C₃| + |C₄|⌉₊ + 1) ^ 2 + mixed_convex_flow + 100

set_option maxHeartbeats 800000 in
theorem main_existence_theorem_diophantine_sieve_existence_3 (hH : uniform_nonempty_property) : ∃ (h_threshold C₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ,
    ∀ {B x witt_vector_root_data Θ : ℝ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {local_embedding : Φ × Fin (r + 1) → grid_function_type} {k₀ : ℤ} {eq eq₁ e' e₂ : ℕ} {D R o ν r_real U δ δ₁ : ℝ},
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η (Fintype.card (integral_section_main Φ β r)) → large_params_struct h η β r k₀ →
    (ceiling_step_count β r : ℝ) ≤ witt_vector_root_data → 1 / β ≤ witt_vector_root_data → Real.exp (-(k₀ * η)) ≤ witt_vector_root_data →
    ∀ s : sieve_construction_estimates.weight_structure_sieve_construction_estimates w sc h η β r Φ (2 ^ eq) (2 ^ eq₁) local_embedding k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → r ≤ sc.n → (eq : ℝ) * Real.log 2 ≤ witt_vector_root_data →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    0 ≤ ν → ν ^ 2 ≤ Fintype.card (Φ × Fin (r + 1)) * r_real → r_real ≤ Θ →
    e' + 3 * ceiling_step_count β r + 2 * sc.n ≤ eq → e₂ + 2 * ceiling_step_count β r + 2 * sc.n ≤ eq₁ → e₂ + 2 * sc.n ≤ e' →
    r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e₂ * Real.log 2 →
    ∃ u : box_sieve_data w sc h η β r Φ local_embedding k₀ e' e₂
        ((∑ l, (normalized_level_factor β r l : ℝ)) * D + C * h * Fintype.card (integral_section_main Φ β r) * total_step_count β r * (r_real + 1))
        (Θ ^ 6) (Θ * o + sc.T ^ (-(9 / 10 : ℝ))) (sc.T ^ (1 / 1000 : ℝ)) 2 (sc.T)⁻¹
        (3 * sc.n * Real.log sc.Y) (U - 3 * Θ) (δ + Real.sqrt η) (8 * δ₁ + Real.sqrt η),
      3 * sc.n * Real.log sc.Y ≤ e' * Real.log 2 → ∀ ζ : ∀ α : Φ × Fin (r + 1), structure_with_cell_distance_bound w sc (2 ^ eq) ((local_embedding α).iterative_join h η),
        (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        corner_distance_structure s.y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
        ∀ J' : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc (2 ^ e') ((apply_scaled_map (β := β) h η local_embedding x).iterative_join h η),
          corner_distance_structure u.u (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J' x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
            ((C * ε + Real.sqrt η) * Real.sqrt (Fintype.card (integral_section_main Φ β r))) := by
  classical
  obtain ⟨mixed_convex_flow, matrix_growth_condition_closure, C₁, C₂, C₃, C₄, hM⟩ := main_prop_holds_main_sieve_estimate_2
  obtain ⟨bounded_approx, h_approx_14, hS⟩ := existence_of_bounded_approximation_with_exponential_decay hH
  obtain ⟨h_diophantine_sieve, hF⟩ := existence_of_parameters_with_bounds_diophantine_sieve_existence (max (max mixed_convex_flow h_approx_14) 100)
  refine ⟨max h_diophantine_sieve bounded_approx, max (max mixed_convex_flow h_approx_14) 100, 9 * |C₁| + |C₃| + 2,
    by have := abs_nonneg C₁; have := abs_nonneg C₃; linarith, fun ce hce => ?_⟩
  obtain ⟨cF, hcF⟩ := hF ce (le_trans (le_max_left _ _) hce)
  obtain ⟨cS, imag_lower_bound⟩ := hS ce (le_trans (le_max_right _ _) hce)
  refine ⟨max (max cF cS) (threshold_bound_formula_diophantine_sieve_existence mixed_convex_flow matrix_growth_condition_closure C₁ C₂ C₃ C₄), ?_⟩
  intro B x witt_vector_root_data Θ w sc h η β r Φ _ _ _ local_embedding k₀ eq eq₁ e' e₂ D R o ν r_real U δ δ₁ hx hSt hN h_right_ne_zero hβ hX s extension_defect threshold_bound_indexing_construction r_nonneg h_poly_eval_zero_2
    hD0 h_threshold_bound_6 h_o_nonneg h_bound_127 hrn heq h_delta_nonneg_3 hδ1 delta_sum_nonneg h_sqrt_bound_10 h_nonneg_12 h_sigma_nu_image product_le_theta he1 e2_intertwining h_ratio_bound_6 h_component_weight_3
  have h_mono_bound_8 := hSt.mono hx (le_trans (le_max_left cF cS) (le_max_left _ _)) le_rfl le_rfl
  obtain ⟨h_omega_tends_zero, -, -, card_lower_bound_4, h_lo_bounded, h_infimum_bound_2, h_matrix_eq, h_sum_bound_3, h_scaled_bound_le_threshold, -⟩ := hcF hx h_mono_bound_8
  have h_mono_7 := hSt.mono hx (le_trans (le_max_right cF cS) (le_max_left _ _))
    (le_trans (le_max_right mixed_convex_flow h_approx_14) (le_max_left _ 100)) le_rfl
  obtain ⟨hsup, -⟩ := imag_lower_bound hx h_mono_7 hN.k_nonpositive hX hrn (le_refl (sc.T ^ (1 / 1000 : ℝ)))
  set c := max (max cF cS) (threshold_bound_formula_diophantine_sieve_existence mixed_convex_flow matrix_growth_condition_closure C₁ C₂ C₃ C₄) with h_c_def_4
  have h_support_ge_100_2 : 100 ≤ c := le_trans (by unfold threshold_bound_formula_diophantine_sieve_existence; omega) (le_max_right _ _)
  set kronecker_det_analytic : ℝ := ((⌈|matrix_growth_condition_closure| + |C₁| + |C₂| + |C₃| + |C₄|⌉₊ + 1 : ℕ) : ℝ) with k_subset_k'
  have h_growth_closure_bound : |matrix_growth_condition_closure| + |C₁| + |C₂| + |C₃| + |C₄| ≤ kronecker_det_analytic := by
    rw [k_subset_k']; push_cast; linarith [Nat.le_ceil (|matrix_growth_condition_closure| + |C₁| + |C₂| + |C₃| + |C₄|)]
  have h_det_ge_one : 1 ≤ kronecker_det_analytic := by rw [k_subset_k']; exact_mod_cast Nat.le_add_left 1 _
  have h_alg_map_in_e : 4 * kronecker_det_analytic ^ 2 + 100 ≤ (c : ℝ) := by
    have h2 : ((threshold_bound_formula_diophantine_sieve_existence mixed_convex_flow matrix_growth_condition_closure C₁ C₂ C₃ C₄ : ℕ) : ℝ) ≤ c := by exact_mod_cast le_max_right _ _
    rw [k_subset_k']; unfold threshold_bound_formula_diophantine_sieve_existence at h2; push_cast at h2 ⊢; linarith [Nat.cast_nonneg (α := ℝ) mixed_convex_flow]
  have h_span_insert : |matrix_growth_condition_closure| ≤ kronecker_det_analytic := by linarith [abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  have hC₁ : |C₁| ≤ kronecker_det_analytic := by linarith [abs_nonneg matrix_growth_condition_closure, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  have hC₂ : |C₂| ≤ kronecker_det_analytic := by linarith [abs_nonneg matrix_growth_condition_closure, abs_nonneg C₁, abs_nonneg C₃, abs_nonneg C₄]
  have nd_coeff_result : |C₃| ≤ kronecker_det_analytic := by linarith [abs_nonneg matrix_growth_condition_closure, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₄]
  have h_transfer_bound : |C₄| ≤ kronecker_det_analytic := by linarith [abs_nonneg matrix_growth_condition_closure, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃]
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_omega_tends_zero.1
  have h_t_pos_2 : 0 < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have positive_lower : 0 < witt_vector_root_data := by linarith [hSt.h_lower_bound_31]
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith [hSt.h_lower_bound_31, hSt.w_le_theta]
  have h_eta_bound_7 : η * witt_vector_root_data ^ 100 ≤ 1 := by
    have h1 := hSt.eta_bound_7
    rw [Real.rpow_neg positive_lower.le, Real.rpow_natCast] at h1
    have hp : 0 < witt_vector_root_data ^ (max (max mixed_convex_flow h_approx_14) 100) := by positivity
    have h3 : η * witt_vector_root_data ^ (max (max mixed_convex_flow h_approx_14) 100) ≤ 1 := by
      calc η * witt_vector_root_data ^ (max (max mixed_convex_flow h_approx_14) 100) ≤ (witt_vector_root_data ^ (max (max mixed_convex_flow h_approx_14) 100))⁻¹ * witt_vector_root_data ^ (max (max mixed_convex_flow h_approx_14) 100) :=
            mul_le_mul_of_nonneg_right h1 hp.le
        _ = 1 := inv_mul_cancel₀ hp.ne'
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [hSt.h_lower_bound_31]) (le_max_right _ _))
      hSt.h_eta_pos_4.le) h3
  have b : base_hypotheses.Base sc.T h sc.Y witt_vector_root_data Θ η (sc.T ^ (1 / 100000 : ℝ)) c kronecker_det_analytic sc.n :=
    { sc_T_lower_bound := h_sc_lower_bound, s_eq_t_pow := rfl
      t_pow_le_h := le_trans (pow_le_pow_right₀ analytic_approx h_support_ge_100_2) hSt.transcendental_adjoin_dedekind_finite.t_pow_le_h
      h_y_bound := card_lower_bound_4.trans h_lo_bounded, h_lower_bound_31 := hSt.h_lower_bound_31, w_le_theta := hSt.w_le_theta
      theta_pow_bound_2 := le_trans (pow_le_pow_right₀ h_defect_lower_bound (le_max_right _ _)) (by convert h_scaled_bound_le_threshold using 2; norm_num)
      cn := hSt.log_bound_31, param_b_n_k_product := hSt.param_b_n_k_product, c_ge_1000 := h_alg_map_in_e, k_lower_bound_2 := h_det_ge_one, h_threshold_8 := hSt.step.h_threshold_8, h_eta_pos_4 := hSt.h_eta_pos_4
      eta_pow_le_one := h_eta_bound_7, h_t_pow_neg_half_le_eta := h_infimum_bound_2.eta_lower_bound_2 }
  have c1_nonneg : ((10 : ℕ) : ℝ) ≤ c := by
    have : (100 : ℝ) ≤ c := by exact_mod_cast h_support_ge_100_2
    push_cast; linarith
  have h_nu_eval : ((20 : ℕ) : ℝ) ≤ c := by
    have : (100 : ℝ) ≤ c := by exact_mod_cast h_support_ge_100_2
    push_cast; linarith
  have h_cast_le_3 : (mixed_convex_flow : ℝ) ≤ c := by exact_mod_cast (le_trans (by unfold threshold_bound_formula_diophantine_sieve_existence; omega) (le_max_right _ _) : mixed_convex_flow ≤ c)
  have h_finrank_sum : (r : ℝ) ≤ sc.n := by exact_mod_cast hrn
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have h_ceil_nonneg : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have hρ : ((total_step_count β r : ℕ) : ℝ) = (ceiling_step_count β r : ℝ) + 2 * r := by unfold total_step_count; push_cast; ring
  have m_pos_2 : (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hM' : (Fintype.card (integral_section_main Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((ceiling_step_count β r : ℝ) + 1) := by
    simp only [integral_section_main, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have card_leq_theta : (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ Θ := by exact_mod_cast hSt.step.names
  have hMM' : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ (Fintype.card (integral_section_main Φ β r) : ℝ) := by
    rw [hM']; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have h_card_bound_59 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ Θ := hMM'.trans card_leq_theta
  have h_locally_noetherian : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have norm_nonneg_z : (0 : ℝ) ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_eq_image : o ≤ 1 := h_bound_127.trans (Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num))
  obtain ⟨congruence_symmetric_2, hS₁, rho_cont_diff, rho_existence⟩ := b.at_power r_nonneg h_poly_eval_zero_2 h_o_nonneg h_eq_image h_ceil_nonneg h_right_ne_zero hr1 h_finrank_sum m_pos_2 h_card_bound_59 norm_nonneg_z heq h_span_insert hρ

  set A := scaled_height h * total_step_count β r * (matrix_growth_condition_closure * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * (eq * Real.log 2) + 1) *
      Real.log sc.T) * (ceiling_step_count β r + 1) + matrix_growth_condition_closure * Real.sqrt (ceiling_step_count β r + 1) * (o + 1)) + 2 with ha_def_2
  have h_single_le_sum : A ≤ 7 / 5 * h * ((total_step_count β r : ℕ) : ℝ) * (12 * kronecker_det_analytic * Θ ^ 4) + 2 := by
    have h0 : 0 ≤ scaled_height h * ((total_step_count β r : ℕ) : ℝ) :=
      mul_nonneg (by unfold scaled_height; linarith [b.h_at_least_one]) (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_left congruence_symmetric_2 h0
    rw [ha_def_2]; unfold scaled_height at this ⊢; linarith
  obtain ⟨h_first_le, h_main_result_11⟩ := b.val_le_p_mul_val rho_cont_diff rho_existence h_single_le_sum
  have norm_quotient_ge_one := b.rho_rr_D_cubic_bound rho_cont_diff rho_existence h_ceil_nonneg h_right_ne_zero hD0 h_threshold_bound_6
  have h_pow_two_cast : ∀ k : ℕ, ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := fun k => by push_cast; rfl
  have log_pow_two_eq : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := fun k => by rw [h_pow_two_cast, Real.log_pow]
  have h_ceil_bound_9 : (ceiling_step_count β r : ℝ) + 1 ≤ (2 : ℝ) ^ ceiling_step_count β r := by
    have : ceiling_step_count β r + 1 ≤ 2 ^ ceiling_step_count β r := (ceiling_step_count β r).lt_two_pow_self
    exact_mod_cast this
  have h4 : (4 : ℝ) ^ ceiling_step_count β r = 2 ^ (2 * ceiling_step_count β r) := by rw [pow_mul]; norm_num
  have hq : (4 : ℝ) ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 * ((2 ^ e' : ℕ) : ℝ) ≤ ((2 ^ eq : ℕ) : ℝ) := by
    rw [h_pow_two_cast, h_pow_two_cast, h4]
    have eval_sum_result := b.T_pow_k_le_two_pow_2n c1_nonneg
    calc (2 : ℝ) ^ (2 * ceiling_step_count β r) * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 * 2 ^ e'
        ≤ 2 ^ (2 * ceiling_step_count β r) * 2 ^ ceiling_step_count β r * 2 ^ (2 * sc.n) * 2 ^ e' := by gcongr
      _ = 2 ^ (2 * ceiling_step_count β r + ceiling_step_count β r + 2 * sc.n + e') := by rw [pow_add, pow_add, pow_add]
      _ ≤ 2 ^ eq := pow_le_pow_right₀ (by norm_num) (by omega)
  have h_witness_7 : sc.T ^ matrix_growth_condition_closure ≤ ((2 ^ e' : ℕ) : ℝ) := by rw [h_pow_two_cast]; exact b.t_pow_C_le_two_pow_E h_span_insert (by omega)
  have hz : Real.log ((2 ^ eq : ℕ) : ℝ) ≤ eq * Real.log 2 := (log_pow_two_eq eq).le
  have hn2 : 2 ≤ sc.n := hSt.step.h_threshold_8
  have h_sum_zero_2 : (4 : ℝ) ≤ eq := by exact_mod_cast (by omega : 4 ≤ eq)
  have coordinate_satisfies_H : (1 : ℝ) ≤ eq * Real.log 2 := by
    have := mul_le_mul h_sum_zero_2 h_locally_noetherian (by norm_num) (by positivity)
    linarith
  have reverse_direction : (r : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ Real.log ((2 ^ e₂ : ℕ) : ℝ) := by
    rw [log_pow_two_eq]; exact h_component_weight_3
  have hq₂ : (4 : ℝ) ^ ceiling_step_count β r * sc.T ^ mixed_convex_flow * ((2 ^ e₂ : ℕ) : ℝ) ≤ ((2 ^ eq₁ : ℕ) : ℝ) := by
    rw [h_pow_two_cast, h_pow_two_cast, h4]
    have hc := b.T_pow_k_le_two_pow_2n h_cast_le_3
    calc (2 : ℝ) ^ (2 * ceiling_step_count β r) * sc.T ^ mixed_convex_flow * 2 ^ e₂ ≤ 2 ^ (2 * ceiling_step_count β r) * 2 ^ (2 * sc.n) * 2 ^ e₂ := by
          gcongr
      _ = 2 ^ (2 * ceiling_step_count β r + 2 * sc.n + e₂) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ eq₁ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h_in_weight_submodule : ((2 ^ e₂ : ℕ) : ℝ) * sc.T ^ 20 ≤ ((2 ^ e' : ℕ) : ℝ) := by
    rw [h_pow_two_cast, h_pow_two_cast]
    have h_pow_le_pow_48 := b.T_pow_k_le_two_pow_2n h_nu_eval
    calc (2 : ℝ) ^ e₂ * sc.T ^ 20 ≤ 2 ^ e₂ * 2 ^ (2 * sc.n) := by gcongr
      _ = 2 ^ (e₂ + 2 * sc.n) := by rw [pow_add]
      _ ≤ 2 ^ e' := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨hP1, hP2⟩ := b.product_bound_by_t_powers (Nat.cast_nonneg (Fintype.card (integral_section_main Φ β r))) card_leq_theta norm_nonneg_z heq
  have h_bilinear_bound_2 : Real.log (∏ _x : integral_section_main Φ β r, (((2 ^ eq : ℕ) : ℕ) : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, log_pow_two_eq]; exact hP1
  have h_log_repr_bound : Real.log (∏ _x : integral_section_main Φ β r, (((2 ^ eq : ℕ) : ℕ) : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, log_pow_two_eq]; exact hP2
  obtain ⟨hN1, hN2, h_scaled_bound_8, ideal_power_membership_2, prime_ideal_div_tools, n_le_iterate, field_extension_transfer⟩ := b.beta_T_bounds extension_defect threshold_bound_indexing_construction heq card_leq_theta
  have parameter_constraints_main : main_hypothesis_bundle_main_sieve_estimate mixed_convex_flow witt_vector_root_data w sc h η β r Φ k₀ (eq * Real.log 2) (3 * sc.n * Real.log sc.Y) U
      (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ)) (r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n)
      δ δ₁ o (sc.T ^ (-(1 / 2 : ℝ))) (sc.T ^ (1 / 100 : ℝ)) :=
    { env := filter_condition_structure.mono (le_trans (le_max_left _ _) (le_max_left _ _)) h_infimum_bound_2
      ceiling_step_bound := h_right_ne_zero, kappa_z_bound := heq, exp_neg_keta_le_three_pow := hX, inv_beta_le_theta := hβ, r_le := hrn, theorem_sieve_with_prime_q0 := hsup
      bound_le_lo := le_rfl, bound_by_t_pow := hN1, u_upper_bound := hN2, us_le_sc_bound := le_rfl, U_at_least_100 := h_scaled_bound_8, base_log_h_leq_log_hT := ideal_power_membership_2
      parameter_bound_2 := prime_ideal_div_tools, card_le := n_le_iterate, theta_sq_bound_3 := field_extension_transfer, delta_nonneg_2 := h_delta_nonneg_3, delta_nonneg_3 := delta_sum_nonneg
      offset_nonneg := h_o_nonneg, error_nonnegativity := Real.rpow_nonneg h_t_pos_2.le _, lam_nonneg := Real.rpow_nonneg h_t_pos_2.le _ }
  have H := fun ε : ℝ => hM (q' := 2 ^ e') (Θ := witt_vector_root_data) (q₂ := 2 ^ e₂) (ε := ε) (def_growth_condition := h * sc.T ^ 2) (S₁ := sc.T)
    (radius_val := sc.T⁻¹) (z := eq * Real.log 2) (R₀ := ⌈A⌉₊)
    hN h_omega_tends_zero s hq h_witness_7 h_matrix_eq hz coordinate_satisfies_H (Nat.le_ceil _) h_main_result_11 hS₁ norm_quotient_ge_one r_nonneg analytic_approx parameter_constraints_main (by linarith)
    reverse_direction hq₂ h_in_weight_submodule h_bilinear_bound_2 h_log_repr_bound
  obtain ⟨log_height_rational_bound, infimum_related_value, h_valuation_iff, -, bound_monotone_exponent⟩ := H 0
  have fractional_tail_monotone : zmod_equidistribution_main.sieve_decay_power sc 7 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
    unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_tail_sum_mono : zmod_equidistribution_main.sieve_decay_power sc 8 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
    unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have spec_seven : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := by unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_nonneg h_t_pos_2.le _
  have h_tail_sum_nonneg_7 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 8 := by unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_nonneg h_t_pos_2.le _
  have h_applied_at_nine : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by unfold zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_nonneg h_t_pos_2.le _
  have h_sub_ne_zero : Θ ^ 100 * zmod_equidistribution_main.sieve_decay_power sc 9 ≤ η :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_defect_lower_bound (le_max_right _ _)) h_applied_at_nine) h_sum_bound_3
  have h_ceil_cases : ((⌈A⌉₊ : ℕ) : ℝ) = 0 ∨ 1 ≤ ((⌈A⌉₊ : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos ⌈A⌉₊ with h0 | h0
    · left; rw [h0]; simp
    · right; exact_mod_cast h0
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_log_height_sum := b.rat_integral_def (a := scaled_height h) (C₃ := C₃) rfl rho_cont_diff rho_existence hM' m_pos_2 h_nonneg_12 h_sigma_nu_image h_o_nonneg h_eq_image h_ceil_nonneg h_right_ne_zero h_ceil_cases h_first_le h_main_result_11 hC₁
  have hrange := b.ratio_plus_correction_bounded (a := scaled_height h) rfl rho_cont_diff rho_existence h_first_le h_ceil_nonneg h_right_ne_zero h_o_nonneg h_eq_image hC₁
  have coeff_correction_bound := b.coefficient_times_correction_bound (a := scaled_height h) rfl rho_cont_diff h_ceil_nonneg h_right_ne_zero h_o_nonneg hC₁
  have derived_log_bound := b.log_linear_inequality_base_hypotheses_derived_bounds hC₂ h_right_ne_zero
  have h_sqrt_inequality := b.sqrt_bounded_expression_inequality hC₂ h_sub_ne_zero fractional_tail_monotone spec_seven hr0 h_finrank_sum h_ceil_nonneg h_right_ne_zero h_o_nonneg h_bound_127
  have error_term_bound_2 := b.error_term_bound_by_sqrt_eta h_transfer_bound h_sub_ne_zero h_tail_sum_mono h_tail_sum_nonneg_7 hr0 h_finrank_sum h_ceil_nonneg h_right_ne_zero h_o_nonneg h_bound_127
  refine ⟨{ u := combine_box_elements h (2 ^ e') ⌈A⌉₊ (lift_scaled_box (β := β) s.y)
            rat := predicate_monotone_upper_predicate_height_bounds log_height_rational_bound hrange (by linarith only [h_log_height_sum]) coeff_correction_bound
            mod := monotone_predicate_height_bounds_3 infimum_related_value le_rfl (b.two_over_a_rho_le_t_inverse (a := scaled_height h) rfl rho_cont_diff)
            abv := mono_in_U_delta (by linarith only [derived_log_bound]) (by linarith only [h_sqrt_inequality]) h_valuation_iff
            upper := fun ζ hζ => le_monotone_in_delta (bound_monotone_exponent ζ hζ) (mul_le_mul_of_nonneg_right
              (by unfold additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h; linarith only [error_term_bound_2]) (Real.sqrt_nonneg _)) }, ?_⟩
  intro hlo ζ hζ ε hε0 epsilon_minus_one_mem box_extension_bound J'
  have h_theta_param_2 : ∀ α, (local_embedding α).valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := fun α => omega_construction_from_constraints hN (s.h_weight_ineq α) (s.weight_bound α) (s.support_outside_range α)
  have log_two_nonneg_3 : 0 ≤ Real.log 2 := by linarith
  have h_log_mul_le : (e' : ℝ) * Real.log 2 ≤ eq * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : e' ≤ eq)) log_two_nonneg_3
  obtain ⟨tail_in_u, h_pow_le_5⟩ := b.bound_by_t_to_the_one_thousandth heq
  have apply_monotone_id : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ Real.log ((2 ^ eq : ℕ) : ℝ) := by rw [log_pow_two_eq]; linarith
  have term_hemrne : Real.log ((2 ^ eq : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [log_pow_two_eq]; exact tail_in_u
  have h2n : (0 : ℝ) ≤ 2 * (sc.n : ℝ) * Real.log 2 := by positivity
  have h_exponent_bound_2 : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ Real.log ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) := by
    rw [log_pow_two_eq]; push_cast; linarith
  have h_log_q_upper : Real.log ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [log_pow_two_eq]; push_cast; linarith
  have h_mem_3 : ((2 ^ eq : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) := by
    rw [h_pow_two_cast, h_pow_two_cast, pow_add]
    exact mul_le_mul_of_nonneg_left (b.T_pow_k_le_two_pow_2n c1_nonneg) (by positivity)
  set J : ∀ α, w.field_sieve_data sc (2 ^ eq) ((local_embedding α).iterative_join h η) := fun α =>
    Classical.choice ((hsup _ (h_theta_param_2 α)).1 (2 ^ eq) apply_monotone_id term_hemrne) with left_kernel_of_one_minus_eps
  have hnα : ∀ α, corner_distance_structure (ζ α).toapproximation_data_field_sieve_construction (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction (2 / sc.T) := by
    intro α
    obtain ⟨h_zeta_3, neg_vector_bound, -⟩ := zmod_equidistribution_main.exists_zeta_with_given_properties h_omega_tends_zero term_hemrne (J α)
    rw [← neg_vector_bound]
    exact zmod_equidistribution_main.zeta_function_bound_zmod_equidistribution_main h_mem_3 h_log_q_upper (Classical.choice ((hsup _ (h_theta_param_2 α)).1 (2 ^ (eq + 2 * sc.n)) h_exponent_bound_2 h_log_q_upper)) (ζ α) h_zeta_3
  have hpi := corner_distance_structure.iInf_mem_x hnα
  have hsq : Real.sqrt (∑ _α : Φ × Fin (r + 1), (2 / sc.T) ^ 2) =
      2 / sc.T * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (by positivity), mul_comm]
  have h_exists_index : corner_distance_structure s.y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
      ((ε + 2 / sc.T) * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := by
    intro X hX
    have h1 := box_extension_bound X hX
    have h2 := hpi X hX
    rw [hsq] at h2
    rw [add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h1 h2)
  have frobenius_power_eq : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * ((2 ^ e' : ℕ) : ℝ) := by
    rw [h_pow_two_cast]; exact b.power_bound_exponential_base_hypotheses_derived_bounds hSt.transcendental_adjoin_dedekind_finite.h_inv_le_tau hlo
  have hfin := (H (ε + 2 / sc.T)).2.2.2.1 apply_monotone_id frobenius_power_eq J h_exists_index J'
  have hm : 1 ≤ Real.sqrt (Fintype.card (integral_section_main Φ β r)) := Real.one_le_sqrt.mpr (m_pos_2.trans hMM')
  have intro_hypothesis_4 : |C₃| ≤ 9 * |C₁| + |C₃| + 2 := by linarith [abs_nonneg C₁]
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := b.error_bound_base_case (a := scaled_height h) (ρ := (total_step_count β r : ℝ)) nd_coeff_result h_sub_ne_zero fractional_tail_monotone spec_seven hr0 h_finrank_sum h_ceil_nonneg h_right_ne_zero h_o_nonneg h_bound_127 rfl rho_cont_diff hε0 hm intro_hypothesis_4
  exact fun X hX => (hfin X hX).trans homogeneous_poly_eval_bound_galois_valuation_analytic_structure

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence
