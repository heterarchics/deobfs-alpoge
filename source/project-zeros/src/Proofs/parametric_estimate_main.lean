module
public import Proofs.main_sieve_estimate_3
public import Proofs.weight_predicate_preservation
public import Proofs.good_point_box_construction
public import Proofs.independence_measure_action
public import Proofs.free_lattice_independence
public import Proofs.approximation_error_bound_4
public import Proofs.parameter_extraction_bound
public import Proofs.zmod_carry_cardinality
public import Proofs.power_tiny_exponent_bound
public import Proofs.approximation_error_bound_5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

def main_parametric_estimate_proposition : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {local_embedding : Φ × Fin (r + 1) → grid_function_type} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e def_growth_condition S₁ radius_val z : ℝ} {R₀ : ℕ} {Θ h_real_value US zc : ℝ} {q₂ : ℕ} [NeZero q₂],
    large_params_struct h η β r k₀ → zmod_equidistribution_main.sieve_condition sc →
    ∀ s : sieve_construction_estimates.weight_structure_sieve_construction_estimates w sc h η β r Φ q q₁ local_embedding k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    matrix_word_data.parameter_constraints_predicate_height_bounds def_growth_condition S₁ radius_val → Real.log q ≤ z → 1 ≤ z →
    scaled_height h * total_step_count β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (ceiling_step_count β r + 1) + C * Real.sqrt (ceiling_step_count β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * total_step_count β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (ceiling_step_count β r + 1) ≤ S₁ → total_step_count β r * (ceiling_step_count β r + 1) ^ 2 * D ≤ def_growth_condition / 10 ^ 10 →
    main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc δ δ₁ o e Λ →
    zc ≤ Real.log q₂ → 4 ^ ceiling_step_count β r * sc.T ^ c * q₂ ≤ q₁ → (q₂ : ℝ) * sc.T ^ 20 ≤ q' →
    Real.log (∏ _x : integral_section_main Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : integral_section_main Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ ζ : ∀ x : integral_section_main Φ β r, structure_with_cell_distance_bound w sc q₂ ((compute_scaled_config (β := β) h η k₀ x).iterative_join h η), (∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ x)) →
      Le zmod_shift_add (combine_box_elements h q' R₀ (lift_scaled_box (β := β) s.y)) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction)
        ((8 * δ₁ + C * zmod_equidistribution_main.sieve_decay_power sc 8 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (ceiling_step_count β r + 1) * o + C * radius_val +
          C * (ceiling_step_count β r + 1) * (e + Λ * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (integral_section_main Φ β r)))

theorem main_parametric_estimate_proved : main_parametric_estimate_proposition := by
  obtain ⟨power_of_two_bound_approximation_framework, composite_bound_approximation_framework, hW⟩ := main_approximation_error_bound.main_theorem_main_approximation_error_bound
  obtain ⟨supported_by_K_only, group_action_orbit_separation, hL⟩ := main_approximation_error_bound.sum_type_family
  obtain ⟨param_bound, closure_weighted_set, hU⟩ := main_sieve_estimate_proof_main_sieve_estimate
  obtain ⟨c, hc₀, finite_prod_swap⟩ := main_approximation_error_bound.parameter_extraction_with_bounds (max 1 (max power_of_two_bound_approximation_framework (max supported_by_K_only param_bound)))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |composite_bound_approximation_framework| + |group_action_orbit_separation| + |closure_weighted_set| + 1 := ⟨_, rfl⟩
  have hKW : composite_bound_approximation_framework ≤ K := by linarith [le_abs_self composite_bound_approximation_framework, abs_nonneg group_action_orbit_separation, abs_nonneg closure_weighted_set]
  have hKL : group_action_orbit_separation ≤ K := by linarith [le_abs_self group_action_orbit_separation, abs_nonneg composite_bound_approximation_framework, abs_nonneg closure_weighted_set]
  have hKU : closure_weighted_set ≤ K := by linarith [le_abs_self closure_weighted_set, abs_nonneg group_action_orbit_separation, abs_nonneg composite_bound_approximation_framework]
  have hK1 : 1 ≤ K := by linarith [abs_nonneg closure_weighted_set, abs_nonneg group_action_orbit_separation, abs_nonneg composite_bound_approximation_framework]
  refine ⟨c, max group_action_orbit_separation (8 * K), ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ local_embedding k₀ D R o ν lo U δ δ₁ S Λ e def_growth_condition S₁ radius_val z R₀ Θ h_real_value US zc q₂ _
    hN hT s hq h_witness_7 h_matrix_eq hz coordinate_satisfies_H hR₀ h_main_result_11 hS₁ hD quadratic_fourier_bound coeff_complex_height_bound hq₂ h_in_weight_submodule h_bilinear_bound_2 h_log_repr_bound ζ hζ
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have s_comp_c_eq : power_of_two_bound_approximation_framework ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc₀
  have supported_by_k_3 : supported_by_K_only ≤ c :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hc₀
  have hcU : param_bound ≤ c :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hc₀
  have hc1 : 1 ≤ c := le_trans (le_max_left _ _) hc₀
  obtain ⟨select_dimension, q₁', R', h_dim_nonneg, h_q1_pos_3, h_dim_select_2, h_dim_select, obtain_tuple_2, h_q1_leq_q1, h_dim_select_3, h_fourth_component_6, p_adic_bound⟩ :=
    finite_prod_swap hN quadratic_fourier_bound (Nat.pos_of_ne_zero (NeZero.ne q₂)) hq₂ h_in_weight_submodule
  haveI : NeZero select_dimension := ⟨h_dim_nonneg.ne'⟩
  haveI : NeZero q₁' := ⟨h_q1_pos_3.ne'⟩
  have h_intro_var_18 := quadratic_fourier_bound.mono s_comp_c_eq
  have hr_applied := quadratic_fourier_bound.mono supported_by_k_3
  have h_mono_4 := quadratic_fourier_bound.mono hcU
  have h_shifted_action_data : main_hypothesis_bundle_main_sieve_estimate param_bound Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 :=
    { env := h_mono_4.env, ceiling_step_bound := h_mono_4.ceiling_step_bound, kappa_z_bound := h_mono_4.kappa_z_bound, exp_neg_keta_le_three_pow := h_mono_4.exp_neg_keta_le_three_pow,
      inv_beta_le_theta := h_mono_4.inv_beta_le_theta, r_le := h_mono_4.r_le, theorem_sieve_with_prime_q0 := h_mono_4.theorem_sieve_with_prime_q0, bound_le_lo := h_mono_4.bound_le_lo,
      bound_by_t_pow := h_mono_4.bound_by_t_pow, u_upper_bound := h_mono_4.u_upper_bound, us_le_sc_bound := h_mono_4.us_le_sc_bound, U_at_least_100 := h_mono_4.U_at_least_100,
      base_log_h_leq_log_hT := h_mono_4.base_log_h_leq_log_hT, parameter_bound_2 := h_mono_4.parameter_bound_2, card_le := h_mono_4.card_le, theta_sq_bound_3 := h_mono_4.theta_sq_bound_3,
      delta_nonneg_2 := le_rfl, delta_nonneg_3 := le_rfl, offset_nonneg := le_rfl, error_nonnegativity := le_rfl, lam_nonneg := le_rfl }
  have h_pos_product_4 : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₂))
  have h_q1_pos_4 : (0 : ℝ) < q₁' := Nat.cast_pos.mpr h_q1_pos_3
  have select_dim_pos : (0 : ℝ) < select_dimension := Nat.cast_pos.mpr h_dim_nonneg
  have h_q1_le : (q₁' : ℝ) ≤ q₁ :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ analytic_approx)) h_q1_leq_q1
  have h_q1_le_q_3 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ analytic_approx)) s.q1_t_pow_le_q
  have h_log_q_le_sct : (q₁' : ℝ) ≤ q := le_trans h_q1_le h_q1_le_q_3
  have h_power_bound_26 : (q₁' : ℝ) * sc.T ^ power_of_two_bound_approximation_framework ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx
      (le_trans (le_max_left _ _) (le_max_right _ _))) (Nat.cast_nonneg _)) h_q1_leq_q1
  have h_zc_le_log_q : zc ≤ Real.log q₁' := le_trans coeff_complex_height_bound (Real.log_le_log h_pos_product_4 h_dim_select_3)
  have log_q_le_sc : Real.log q₁' ≤ z := le_trans (Real.log_le_log h_q1_pos_4 h_log_q_le_sct) hz
  have log_le_us : Real.log q₁' ≤ US := by
    have h1 := quadratic_fourier_bound.u_upper_bound
    have h2 := quadratic_fourier_bound.U_at_least_100
    have h3 : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
    have h4 := Real.rpow_nonneg valuation_subring_integral.le (1 / 2000 : ℝ)
    linarith
  have h_unit_submodule_prod : ∀ x : integral_section_main Φ β r,
      ∃ ζ' : structure_with_cell_distance_bound w sc q₁' ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ' := fun x =>
    (quadratic_fourier_bound.theorem_sieve_with_prime_q0 (compute_weighted_sum (β := β) h η k₀ x) (predicate_preservation_via_alternate_construction hN _ (Nat.lt_succ_iff.mp x.2.isLt))).2 q₁' h_zc_le_log_q log_le_us
  choose h_approx_struct h_zeta_in_k using h_unit_submodule_prod
  by_cases omega1_relation : Fintype.card (integral_section_main Φ β r) = 0
  · haveI : IsEmpty (integral_section_main Φ β r) := Fintype.card_eq_zero_iff.mp omega1_relation
    have hsub : ∀ a b : (∀ _x : integral_section_main Φ β r, ZMod q'), a = b := fun a b => funext fun x => isEmptyElim x
    rw [omega1_relation, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    unfold Le
    refine ⟨fun d => ⟨fun a b _ => hsub a b, fun b => ⟨b, hsub _ _⟩⟩, fun A X _ => ?_⟩
    have hA : (fun o => zmod_shift_add (A o) (X o)) = A := funext fun o => hsub _ _
    simp [hA]
  have h_prod_bound_2 := hW hN s h_intro_var_18 hz h_power_bound_26 h_zc_le_log_q h_bilinear_bound_2 h_approx_struct h_zeta_in_k
  have h_valuation_comap := hL (max group_action_orbit_separation (8 * K)) (le_max_left _ _) hN hT s hq h_witness_7 h_matrix_eq hz coordinate_satisfies_H hR₀ h_main_result_11 hS₁ hD hr_applied h_dim_select
    obtain_tuple_2 h_log_q_le_sct h_bilinear_bound_2 h_log_repr_bound h_fourth_component_6 p_adic_bound h_approx_struct h_zeta_in_k _ h_prod_bound_2
  have hUle := hU hN h_shifted_action_data obtain_tuple_2 h_dim_select_2 h_zc_le_log_q coeff_complex_height_bound log_q_le_sc h_fourth_component_6 p_adic_bound h_approx_struct h_zeta_in_k ζ hζ
  have hbij : ∀ d : (∀ _x : integral_section_main Φ β r, ZMod q₂),
      Function.Bijective fun a : (∀ _x : integral_section_main Φ β r, ZMod q') => zmod_shift_add a d := by
    intro d
    have hf : (fun a : (∀ _x : integral_section_main Φ β r, ZMod q') => zmod_shift_add a d) =
        fun a => a + fun x => ((d x).val : ZMod q') := by
      funext a x
      rfl
    rw [hf]
    exact (Equiv.addRight _).bijective
  have hM1 : (1 : ℝ) ≤ Fintype.card (integral_section_main Φ β r) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr omega1_relation
  have place_log_norm_bound : (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := quadratic_fourier_bound.env.size_le_t_pow
  have t_plus_s1_ne : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg valuation_subring_integral.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have g_nonzero_tau : (0 : ℝ) ≤ Fintype.card (integral_section_main Φ β r) * sc.T ^ (-10 : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg valuation_subring_integral.le _)
  have hτ1 : (Fintype.card (integral_section_main Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 :=
    calc (Fintype.card (integral_section_main Φ β r) : ℝ) * sc.T ^ (-10 : ℝ)
        ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right place_log_norm_bound (Real.rpow_nonneg valuation_subring_integral.le _)
      _ = sc.T ^ ((1 / 1000 : ℝ) + (-10)) := (Real.rpow_add valuation_subring_integral _ _).symm
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
  have hsum : (∑ _x : integral_section_main Φ β r, (q₂ : ℝ) / select_dimension) ≤ Fintype.card (integral_section_main Φ β r) * sc.T ^ (-10 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [t_plus_s1_ne, div_le_iff₀ select_dim_pos, inv_mul_eq_div, le_div_iff₀ (pow_pos valuation_subring_integral 10)]
    exact h_dim_select_2
  have hs := main_approximation_error_bound.carry_mismatch_cardinality_bound (σ := integral_section_main Φ β r) (Q := fun _ => q') (q := fun _ => select_dimension) (p := fun _ => q₂)
  have hMod := valuation_ordering_from_box_construction (q' := q') hN.h_pos hN.h_r_ge_one_2 R₀ (lift_scaled_box (β := β) s.y) h_log_repr_bound
  have hτ : ((Finset.univ.filter fun p : (∀ _x : integral_section_main Φ β r, ZMod q') × (∀ _x : integral_section_main Φ β r, ZMod select_dimension) ×
        (∀ _x : integral_section_main Φ β r, ZMod q₂) =>
        zmod_shift_add (zmod_shift_add p.1 p.2.2) p.2.1 ≠ zmod_shift_add p.1 (zmod_shift_add p.2.1 p.2.2)).card : ℝ) ≤
      ((Fintype.card (integral_section_main Φ β r) : ℝ) * sc.T ^ (-10 : ℝ)) *
        (Fintype.card (∀ _x : integral_section_main Φ β r, ZMod q') * Fintype.card (∀ _x : integral_section_main Φ β r, ZMod select_dimension) *
          Fintype.card (∀ _x : integral_section_main Φ β r, ZMod q₂)) := by
    have h' := le_trans hs (mul_le_mul_of_nonneg_right hsum (by positivity))
    first
    | exact h'
    | (convert h' using 3 <;> simp)
  have hch := matrix_word_data.le_composition_bound (zmod_shift_add_2 := zmod_shift_add) (τ := (Fintype.card (integral_section_main Φ β r) : ℝ) * sc.T ^ (-10 : ℝ))
    h_valuation_comap hUle hbij g_nonzero_tau hτ1 (by
      convert hτ using 3 <;>
        first
        | exact Finset.filter_congr_decidable _ _ _
        | exact Fintype.card_congr' rfl
        | (congr; done)
        | simp) hMod
  refine matrix_word_data.le_monotone_in_delta hch ?_
  have height_product_bound : sc.T ≤ h := le_trans (le_self_pow₀ analytic_approx (by omega)) quadratic_fourier_bound.env.t_upper_bound
  have rho_cont_diff : (1 : ℝ) ≤ total_step_count β r := by
    have : 1 ≤ total_step_count β r := by
      unfold total_step_count
      have := hN.h_r_ge_one_2
      omega
    exact_mod_cast this
  have last_component_8 : sc.T ≤ scaled_height h * total_step_count β r := by
    have := mul_le_mul_of_nonneg_left rho_cont_diff (le_trans valuation_subring_integral.le height_product_bound)
    unfold scaled_height
    linarith
  have h_j_bound_2 := main_approximation_error_bound.power_tiny_exponent_bound hT hM1 place_log_norm_bound last_component_8
  set m := Real.sqrt (Fintype.card (integral_section_main Φ β r)) with hm
  have hm1 : 1 ≤ m := by
    rw [hm, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  set a := zmod_equidistribution_main.sieve_decay_power sc 8 with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg valuation_subring_integral.le _
  have corollary_Q : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.h_eta_pos_4.le (Real.sqrt_nonneg _)
  have h_o_nonneg : 0 ≤ Real.sqrt (ceiling_step_count β r + 1) * o := mul_nonneg (Real.sqrt_nonneg _) quadratic_fourier_bound.offset_nonneg
  have moller_character_formula : 0 ≤ radius_val := le_trans (by have := h_matrix_eq.h_height_lower_bound_2; positivity) h_matrix_eq.delta_lower_bound
  have rational_in_zmultiples_implies_zero : 0 ≤ ((ceiling_step_count β r : ℝ) + 1) * (e + Λ * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S) :=
    mul_nonneg (by positivity) (add_nonneg quadratic_fourier_bound.error_nonnegativity (mul_nonneg quadratic_fourier_bound.lam_nonneg (Real.sqrt_nonneg _)))
  have hδ₁ : 0 ≤ δ₁ * m := mul_nonneg quadratic_fourier_bound.delta_nonneg_3 (by linarith)
  have exponential_map_definition : 0 ≤ a * m := mul_nonneg ha0 (by linarith)
  have auxiliary_expr_a23 : 0 ≤ η * Real.sqrt (r * Θ) * m := mul_nonneg corollary_Q (by linarith)
  have h_flat_case_cond : 0 ≤ Real.sqrt (ceiling_step_count β r + 1) * o * m := mul_nonneg h_o_nonneg (by linarith)
  have cubic_expansion_param : 0 ≤ radius_val * m := mul_nonneg moller_character_formula (by linarith)
  have q_parameter : 0 ≤ ((ceiling_step_count β r : ℝ) + 1) * (e + Λ * additive_combinatorics_sieve.sqrt_three_tau_power_plus_tau_h (sc.T ^ (-3 : ℝ)) S) * m := mul_nonneg rational_in_zmultiples_implies_zero (by linarith)
  have h_mv_poly_subst_adjoin : 8 * K ≤ max group_action_orbit_separation (8 * K) := le_max_right _ _
  have hX : ∀ X Y t : ℝ, X ≤ Y → 0 ≤ t → X * t ≤ Y * t := fun X Y t h ht => mul_le_mul_of_nonneg_right h ht
  have aeval_homogeneous_scaling_span_integrality_transcendence : a ≤ a * m := le_mul_of_one_le_right ha0 hm1
  linarith [hX _ _ _ hKW exponential_map_definition, hX _ _ _ hKW q_parameter, hX _ _ _ hKL exponential_map_definition, hX _ _ _ hKL h_flat_case_cond, hX _ _ _ hKL cubic_expansion_param,
    hX _ _ _ hKL q_parameter, hX _ _ _ hKU exponential_map_definition, hX _ _ _ hKU auxiliary_expr_a23, hX _ _ _ h_mv_poly_subst_adjoin exponential_map_definition, hX _ _ _ h_mv_poly_subst_adjoin auxiliary_expr_a23, hX _ _ _ h_mv_poly_subst_adjoin h_flat_case_cond,
    hX _ _ _ h_mv_poly_subst_adjoin cubic_expansion_param, hX _ _ _ h_mv_poly_subst_adjoin q_parameter, hX _ _ _ hK1 exponential_map_definition, hX _ _ _ hK1 auxiliary_expr_a23, hX _ _ _ hK1 h_flat_case_cond, hX _ _ _ hK1 cubic_expansion_param,
    hX _ _ _ hK1 q_parameter]

end spectral_character_approximation.main_sieve_estimate
