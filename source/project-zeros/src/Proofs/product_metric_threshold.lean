module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.locality_smoothed_measure
public import Proofs.embedding_height_approximation
public import Proofs.rational_approximation_bounds_4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.threshold_monotonicity_and_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate
open entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

private theorem product_metric_lipschitz_threshold_monotonicity_and_approximation_bounds {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

private theorem fiber_product_bound_threshold_monotonicity_and_approximation_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {S δ : ℝ} (hS : 100 ≤ S) (h_delta_le_s : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (ω : prime_weight_structure)
    (hΛ : S ^ 70 ≤ ω.Λ) (hN : (Fintype.card σ : ℝ) ≤ S) {F : ∀ α, approximation_data_field_sieve_construction w (Γ α)} {R D o : ℝ}
    (hRS : R ≤ S) (h_last_hyp_2 : D ≤ S) (h : ∀ α, shift_invariance_bounds (F α) R D o) :
    shift_invariance_bounds (approximation_data_field_sieve_construction.iInf_mem_x F) (Fintype.card σ * R + δ)
      (Fintype.card σ * D + 2 * 10 ^ 5 * Fintype.card σ * (Fintype.card σ * R + 1) * Real.log S)
      (Fintype.card σ * o + δ) := by
  intro X hX
  have h_not_in_ideal_3 : ∀ α, uniform_random_variable fun o => X o α := fun α =>
    ((indep_pi_iff (E := fun α o => X o α)).1 hX).1 α
  have h' : ∀ α, ∃ v, IsRat w.d v R D ∧ dist v ((F α).Y fun o => X o α) ≤ o := fun α => h α _ (h_not_in_ideal_3 α)
  choose u hu hdu using h'
  obtain ⟨v, boolean_component_weight, h_forall_k_j, -⟩ := rat_approx_finite_set w.f_prime_additive ω hS h_delta_le_s hδ₁ Finset.univ
    (by rw [Finset.card_univ]; exact hN) (u := u) (R := fun _ => R) (B := fun _ => D)
    (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => h_last_hyp_2) hΛ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at boolean_component_weight h_forall_k_j
  refine ⟨v, boolean_component_weight, ?_⟩
  have hsum : dist (span_of_finset_pairwise Finset.univ u) (span_of_finset_pairwise Finset.univ fun α => (F α).Y fun o => X o α) ≤
      Fintype.card σ * o := by
    refine (product_metric_lipschitz_threshold_monotonicity_and_approximation_bounds _ _ _).trans ?_
    calc ∑ α, dist (u α) ((F α).Y fun o => X o α) ≤ ∑ _α : σ, o := Finset.sum_le_sum fun α _ => hdu α
      _ = Fintype.card σ * o := by simp
  have distance_triangle_ineq := dist_triangle v (span_of_finset_pairwise Finset.univ u) (span_of_finset_pairwise Finset.univ fun α => (F α).Y fun o => X o α)
  show dist v (span_of_finset_pairwise Finset.univ fun α => (F α).Y fun o => X o α) ≤ Fintype.card σ * o + δ
  linarith

private theorem parameter_inequality_chain_threshold_monotonicity_and_approximation_bounds {T G m ρ a p : ℝ} (hT : 10 ^ 6 ≤ T) (hG : T ^ 3 ≤ G) (hm0 : 0 ≤ m)
    (hm : m ≤ T ^ (1 / 1000 : ℝ)) (rho_cont_diff : 1 ≤ ρ) (hρ : ρ ≤ 2 * T) (ha0 : 0 ≤ a) (hp0 : 0 ≤ p)
    (hap : a + p ≤ 2 * T) :
    ρ ≤ G ^ 2 ∧ m * G + (G ^ 2)⁻¹ ≤ G ^ 2 ∧
    m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ G ^ 16 / 10 ^ 9 ∧
    a + p ≤ G ^ 2 ∧ T ≤ G ^ 2 ∧
    ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 ≤
      G ^ 2 / 4 ∧
    ρ * (m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16)) + (G ^ 2) ^ 6 * Real.log (G ^ 16) +
      (a + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ G ^ 16 / 10 ^ 9 ∧
    ρ⁻¹ ≤ G ^ 2 ∧
    ρ⁻¹ * (ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2) +
      (G ^ 2)⁻¹ ≤ G ^ 2 ∧
    ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) + (G ^ 2)⁻¹ ≤
      T ^ (-((1 / 3 : ℝ) ^ 6)) := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have iterated_tower_bounds_2 : T ≤ T ^ 2 := le_self_pow₀ analytic_approx (by norm_num)
  have h_endomorphism_invariance : T ^ 3 = T * T ^ 2 := by ring
  have h_finrank_bound_4 : 1000 * T ^ 2 ≤ G :=
    calc 1000 * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T ^ 3 := by ring
      _ ≤ G := hG
  have h_ideal_gen_prop : T ≤ G := by linarith [pow_two_nonneg T]
  have two_t_le_g : 2 * T ≤ G := by linarith [pow_two_nonneg T]
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G := by linarith
  have h_min_spec : (0 : ℝ) < G := by linarith
  have h_iso : G ≤ G ^ 2 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
  have g_sq_pos : (0 : ℝ) < G ^ 2 := by positivity
  have h_delta_nonneg_3 : (0 : ℝ) < (G ^ 2)⁻¹ := by positivity
  have delta_eq_pderiv : (G ^ 2)⁻¹ * G ^ 2 = 1 := inv_mul_cancel₀ g_sq_pos.ne'
  have h_one_le_sq_2 : (1 : ℝ) ≤ G ^ 2 := one_le_pow₀ wronskian_valuation_bounds_2
  have hδ1 : (G ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_one_le_sq_2
  have h_le_self_pow_5 : G ^ 2 = G * G := by ring
  have h_applied_8 : m ≤ T := hm.trans (by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = T := Real.rpow_one _)
  have h_log_nonneg_57 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos h_min_spec).trans (by linarith)
  have h_log_abs_norm : Real.log T ≤ T := (Real.log_le_sub_one_of_pos valuation_subring_integral).trans (by linarith)
  have log_pow_bound : Real.log (G ^ 16) ≤ 16 * G := by rw [Real.log_pow]; push_cast; linarith
  have log_nonneg_2 : 0 ≤ Real.log (G ^ 16) := Real.log_nonneg (one_le_pow₀ wronskian_valuation_bounds_2)
  have log_ratio_bound_6 : Real.log (T / (G ^ 2)⁻¹) ≤ 3 * G := by
    rw [div_inv_eq_mul, Real.log_mul valuation_subring_integral.ne' g_sq_pos.ne', Real.log_pow]; push_cast; linarith
  have log_ratio_nonneg_4 : 0 ≤ Real.log (T / (G ^ 2)⁻¹) :=
    Real.log_nonneg (by rw [div_inv_eq_mul]; nlinarith)
  have subgroup_index_finite : m * G ≤ T * G := mul_le_mul_of_nonneg_right h_applied_8 h_min_spec.le
  have t_g_nonneg : 0 ≤ T * G := by positivity
  have hD1 : m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ 7 * 10 ^ 6 * (T ^ 2 * G ^ 2) := by
    have e1 : (1 : ℝ) ≤ T * G := one_le_mul_of_one_le_of_one_le analytic_approx wronskian_valuation_bounds_2
    have e2 : m * G + 1 ≤ 2 * (T * G) := by linarith
    have eval_rename_sum_inr_eq_aeval_map : 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ 2 * 10 ^ 5 * T * (2 * (T * G)) * (16 * G) := by
      have : 0 ≤ m * G + 1 := by positivity
      gcongr
    have bounded_rational_projection_from_linear_map : T * G ≤ T ^ 2 * G ^ 2 := mul_le_mul iterated_tower_bounds_2 h_iso h_min_spec.le (by positivity)
    have bounded_height_and_index_main_implication : 2 * 10 ^ 5 * T * (2 * (T * G)) * (16 * G) = 6400000 * (T ^ 2 * G ^ 2) := by ring
    linarith
  have h_d_ge_one : 0 ≤ m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) := by positivity
  have sc_t_le_g_sq : T ^ 2 * G ^ 2 ≤ G ^ 4 := by
    have : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ valuation_subring_integral.le h_ideal_gen_prop 2
    calc T ^ 2 * G ^ 2 ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = G ^ 4 := by ring
  have h_implication : G ^ 4 ≤ G ^ 14 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
  have seq_bound_2 : (10 : ℝ) ^ 18 ≤ G ^ 2 := by
    have reduction_coordinate_height_dichotomy : ((10 : ℝ) ^ 6) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    have : (10 : ℝ) ^ 18 ≤ G := by norm_num at reduction_coordinate_height_dichotomy ⊢; linarith
    linarith
  have h_log_pow_eq : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ 16 * G ^ 13 := by
    have : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) :=
      mul_le_mul_of_nonneg_left log_pow_bound (by positivity)
    calc (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) := this
      _ = 16 * G ^ 13 := by ring
  have h_lift_2 : G ^ 13 ≤ G ^ 14 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
  have gamma_fourteen_nonneg : 10 ^ 9 * (10 ^ 8 * G ^ 14) ≤ G ^ 16 := by
    have e : G ^ 16 = 10 ^ 18 * G ^ 14 + (G ^ 2 - 10 ^ 18) * G ^ 14 := by ring
    have : (0 : ℝ) ≤ (G ^ 2 - 10 ^ 18) * G ^ 14 := mul_nonneg (by linarith) (by positivity)
    nlinarith
  have valuation_compat_expansion : ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 ≤
      250 * (T ^ 2 * G) := by
    have f1 : ρ * (m * G + (G ^ 2)⁻¹) ≤ 2 * T * (T * G + 1) :=
      mul_le_mul hρ (by linarith) (by positivity) (by linarith)
    have f2 : 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) ≤ 20 * (3 * T) * T * (4 * G) := by
      gcongr
      · linarith
      · linarith
    have swap_first_second_components : T ≤ T ^ 2 * G := le_trans iterated_tower_bounds_2 (le_mul_of_one_le_right (by positivity) wronskian_valuation_bounds_2)
    have q_factor : 2 * T * (T * G + 1) = 2 * (T ^ 2 * G) + 2 * T := by ring
    have h_witness_15 : 20 * (3 * T) * T * (4 * G) = 240 * (T ^ 2 * G) := by ring
    linarith
  have mono_bound_2 : 250 * (T ^ 2 * G) ≤ G ^ 2 / 4 := by
    have : 1000 * T ^ 2 * G ≤ G * G := mul_le_mul_of_nonneg_right h_finrank_bound_4 h_min_spec.le
    have e : 250 * (T ^ 2 * G) = (1000 * T ^ 2 * G) / 4 := by ring
    rw [e, h_le_self_pow_5]
    linarith
  have integral_valued_implies_bounded_denominator : 2 * T * G ≤ G * G := mul_le_mul_of_nonneg_right two_t_le_g h_min_spec.le
  have nonneg_expression : 0 ≤ ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) +
      a + 2 := by positivity
  have rho_inverse_bound : ρ⁻¹ * (ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) +
      a + 2) ≤ ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 :=
    mul_le_of_le_one_left nonneg_expression (inv_le_one_of_one_le₀ rho_cont_diff)
  refine ⟨by linarith, by linarith, ?_, by linarith, by linarith, valuation_compat_expansion.trans mono_bound_2, ?_, ?_, by linarith, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · have g1 : ρ * (m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16)) ≤ (2 * T) * (7 * 10 ^ 6 * G ^ 4) :=
      mul_le_mul hρ (hD1.trans (by linarith)) h_d_ge_one (by linarith)
    have g2 : (a + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (2 * T + 2) * (16 * G ^ 13) := by
      rw [mul_assoc]
      exact mul_le_mul (by linarith) h_log_pow_eq (by positivity) (by linarith)
    have eta2_over_eta3_cubed : T * G ^ 4 ≤ G ^ 14 := by
      have e : G ^ 5 ≤ G ^ 14 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
      have e' : T * G ^ 4 ≤ G * G ^ 4 := mul_le_mul_of_nonneg_right h_ideal_gen_prop (by positivity)
      have e'' : G * G ^ 4 = G ^ 5 := by ring
      linarith
    have integer_null_vector_existence_result : (2 * T) * (7 * 10 ^ 6 * G ^ 4) = 14000000 * (T * G ^ 4) := by ring
    have auxiliary_lie_divisor_coefficient_bound : (2 * T + 2) * (16 * G ^ 13) = 32 * (T * G ^ 13) + 32 * G ^ 13 := by ring
    have analytic_zeta_polynomial_dependence_result : T * G ^ 13 ≤ G ^ 14 := by
      have : G ^ 14 = G * G ^ 13 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h_ideal_gen_prop (by positivity)
    rw [le_div_iff₀ (by norm_num)]
    linarith
  · exact (inv_le_one_of_one_le₀ rho_cont_diff).trans h_one_le_sq_2
  ·
    have h_delta_bound_3 : (0 : ℝ) < ρ := by linarith
    have hY : 0 ≤ (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ := by positivity
    have ceiling_quotient_formula : ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) =
        m * (1 / T) + (G ^ 2)⁻¹ + ρ⁻¹ * ((G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) := by
      field_simp
      ring
    have degree_formula_local_embedding_approximation : ρ⁻¹ * ((G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) ≤
        (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ :=
      mul_le_of_le_one_left hY (inv_le_one_of_one_le₀ rho_cont_diff)
    have unit_shift_lemma : (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ ≤ (6 * T + 3) * (G ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) h_delta_nonneg_3.le
    have pair_four_eq_neg_2 : (12 * T) * (G ^ 2)⁻¹ ≤ 1 / T := by
      rw [le_div_iff₀ valuation_subring_integral]
      have : 12 * T * T ≤ G ^ 2 := by linarith [pow_two T, iterated_tower_bounds_2]
      calc 12 * T * (G ^ 2)⁻¹ * T = (12 * T * T) * (G ^ 2)⁻¹ := by ring
        _ ≤ G ^ 2 * (G ^ 2)⁻¹ := mul_le_mul_of_nonneg_right this h_delta_nonneg_3.le
        _ = 1 := by rw [mul_comm]; exact delta_eq_pderiv
    have pair_five_eq_inv : ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) + (G ^ 2)⁻¹ ≤
        (m + 1) / T := by
      rw [ceiling_quotient_formula]
      have : m * (1 / T) + 1 / T = (m + 1) / T := by ring
      have delta_in_t : (G ^ 2)⁻¹ ≤ T * (G ^ 2)⁻¹ := le_mul_of_one_le_left h_delta_nonneg_3.le analytic_approx
      have nonzero_weight_existence_main_implication_chains_2 : (6 * T + 3) * (G ^ 2)⁻¹ = 6 * (T * (G ^ 2)⁻¹) + 3 * (G ^ 2)⁻¹ := by ring
      have h_weight : (12 * T) * (G ^ 2)⁻¹ = 12 * (T * (G ^ 2)⁻¹) := by ring
      linarith
    refine pair_five_eq_inv.trans ?_
    have hx : (1 / 2 : ℝ) + 1 / 1000 ≤ 1 - (1 / 3 : ℝ) ^ 6 := by norm_num
    have eval_nonzero : T ^ ((1 / 2 : ℝ) + 1 / 1000) ≤ T ^ (1 - (1 / 3 : ℝ) ^ 6) :=
      Real.rpow_le_rpow_of_exponent_le analytic_approx hx
    rw [Real.rpow_add valuation_subring_integral] at eval_nonzero
    have hsq : (2 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt' (by norm_num)).2 (by linarith)
    have h_witness_27 : (1 : ℝ) ≤ T ^ (1 / 1000 : ℝ) := Real.one_le_rpow analytic_approx (by norm_num)
    have h_two_y_is_unit : 2 * T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_right hsq (by linarith)
    have hm1 : m + 1 ≤ T ^ (1 - (1 / 3 : ℝ) ^ 6) := by linarith
    rw [show -((1 / 3 : ℝ) ^ 6) = (1 - (1 / 3 : ℝ) ^ 6) - 1 by ring, Real.rpow_sub valuation_subring_integral, Real.rpow_one]
    exact div_le_div_of_nonneg_right hm1 valuation_subring_integral.le

theorem existence_of_good_c_main : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ}
    {k₀ : ℤ} {Θ z lo U h_real_value US zc δ δ₁ o e Λ : ℝ} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {st : integral_section_main Φ β r → ℕ → ℝ → ℝ≥0},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc δ δ₁ o e Λ → Real.log Q ≤ sc.T →
    ∀ ζ : ∀ x : integral_section_main Φ β r, structure_with_cell_distance_bound w sc Q (st x), (∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ x)) → ∀ i : Fin 3,
    approximable_by_ball (half_sum_def (β := β) (some (three_point_finset i)) Q' (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction)) (sc.G ^ 2) (zmod_equidistribution_main.sieve_decay_power sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc Φ _ _ h η β r k₀ Θ z lo U h_real_value US zc δ δ₁ o e Λ Q Q' _ _ st h_root_intro quadratic_fourier_bound hQ ζ hζ i
  have env := quadratic_fourier_bound.env
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  set G := sc.G with h_zero_2
  set T := sc.T with ht_def
  have valuation_power_ratio_2 : (10 : ℝ) ^ 6 ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) env.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have norm_le_one_2 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ analytic_approx) env.t_upper_bound
  have h_ideal_gen_prop : T ^ 3 ≤ G :=
    calc T ^ 3 ≤ T ^ 3000 := pow_le_pow_right₀ analytic_approx (by norm_num)
      _ ≤ (h * T) ^ 3000 := pow_le_pow_left₀ valuation_subring_integral.le (le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2) _
      _ ≤ G := env.threshold_bound_5
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ analytic_approx) h_ideal_gen_prop
  have h_min_spec : (0 : ℝ) < G := by linarith
  have ten_pow_eighteen_le : (10 : ℝ) ^ 18 ≤ G := by
    have reduction_coordinate_height_dichotomy : ((10 : ℝ) ^ 6) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) valuation_power_ratio_2 3
    norm_num at reduction_coordinate_height_dichotomy ⊢
    linarith
  have h_mapped_matrix : G ^ 3000 ≤ sc.ω.Λ := env.g_power_le_omega
  have h_applied_8 : (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := env.size_le_t_pow
  have hm0 : (0 : ℝ) ≤ Fintype.card (integral_section_main Φ β r) := Nat.cast_nonneg _
  have root_le_t : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = T := Real.rpow_one _
  have beta_ne_zero := h_root_intro.beta_pos_x
  have mod_range_le := h_root_intro.beta_bound_4
  have h_theta_lower : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ beta_ne_zero]; linarith
    linarith [quadratic_fourier_bound.inv_beta_le_theta]
  have h_scaled_bound_le_threshold : Θ ≤ T := by
    have h1 : Θ ≤ Θ ^ 3000 := le_self_pow₀ (by linarith) (by norm_num)
    linarith [env.theta_power_bound_5]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h_root_intro.h_r_ge_one_2
  have radius_bound_2 : 2 * (r : ℝ) ≤ ceiling_step_count β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (ceiling_step_count β r : ℝ) := by unfold ceiling_step_count; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ beta_ne_zero]; nlinarith
    linarith
  have ceiling_le_sc_t : (ceiling_step_count β r : ℝ) ≤ T := le_trans quadratic_fourier_bound.ceiling_step_bound h_scaled_bound_le_threshold
  have h_teichmuller_mem : ((total_step_count β r : ℝ≥0) : ℝ) = (ceiling_step_count β r : ℝ) + 2 * r := by simp [total_step_count]
  have hpc : (((2 * r : ℝ≥0)) : ℝ) = 2 * r := by push_cast; ring
  have key := parameter_inequality_chain_threshold_monotonicity_and_approximation_bounds (T := T) (G := G) (m := (Fintype.card (integral_section_main Φ β r) : ℝ))
    (ρ := ((total_step_count β r : ℝ≥0) : ℝ)) (a := (ceiling_step_count β r : ℝ)) (p := (((2 * r : ℝ≥0)) : ℝ)) valuation_power_ratio_2 h_ideal_gen_prop hm0 h_applied_8
    (by rw [h_teichmuller_mem]; linarith) (by rw [h_teichmuller_mem]; linarith) (Nat.cast_nonneg _) (by rw [hpc]; positivity)
    (by rw [hpc]; linarith)
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, pair_four_eq_neg_2, pair_five_eq_inv, bounded_isotropic_set_cardinality, ackermann_7_realization, ackermann_8_realization, ackermann_9_realization, ackermann_10_realization⟩ := key
  have term_pfijol : G ≤ G ^ 2 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
  have h_pow_bound_26 : G ≤ G ^ 16 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
  have g_sq_pos : (0 : ℝ) < G ^ 2 := by positivity
  have h_matrix_eq : parameter_constraints_predicate_height_bounds (G ^ 16) (G ^ 2) (G ^ 2)⁻¹ :=
    { s_lower_bound_2 := by linarith
      h_height_lower_bound_2 := by  linarith only [ten_pow_eighteen_le, term_pfijol]
      s_one_le_s := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
      s1_pow_eight_le_s := le_of_eq (by rw [← pow_mul])
      delta_lower_bound := by rw [one_div]
      delta_le_one_3 := inv_le_one_of_one_le₀ (one_le_pow₀ wronskian_valuation_bounds_2)
      leaf_x := ⟨sc.ω, by
        rw [← pow_mul]
        exact (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by omega)).trans h_mapped_matrix⟩ }
  have hcell : ∀ x, shift_invariance_bounds (ζ x).toapproximation_data_field_sieve_construction G G (1 / T) := fun x X hX => (hζ x).approx X hX
  have hpi := fiber_product_bound_threshold_monotonicity_and_approximation_bounds (S := G ^ 16) (δ := (G ^ 2)⁻¹) (by linarith)
    (by rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)))
    h_matrix_eq.delta_le_one_3 sc.ω (by rw [← pow_mul]; exact (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by omega)).trans h_mapped_matrix)
    (by linarith [le_trans (le_self_pow₀ analytic_approx (by norm_num : (3 : ℕ) ≠ 0)) h_ideal_gen_prop]) h_pow_bound_26 h_pow_bound_26 hcell
  have hH : Real.log (∏ _α : integral_section_main Φ β r, (Q : ℝ)) ≤ T ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
    have : (Fintype.card (integral_section_main Φ β r) : ℝ) * Real.log Q ≤ T * T :=
      mul_le_mul (h_applied_8.trans root_le_t) hQ (Real.log_natCast_nonneg Q) valuation_subring_integral.le
    nlinarith
  have h2 := predicate_smul_bound h_matrix_eq (total_step_count β r : ℝ≥0) ceiling_quotient_formula degree_formula_local_embedding_approximation unit_shift_lemma hpi
  have h3 := sieve_equidistribution.transformed_Y_entropy_bound (q' := fun _ : integral_section_main Φ β r => Q') h_matrix_eq (some (three_point_finset i)) (2 * r : ℝ≥0) pair_four_eq_neg_2
    (σ := T) analytic_approx pair_five_eq_inv hH (bounded_isotropic_set_cardinality.trans (by linarith)) ackermann_7_realization h2
  have h4 := predicate_smul_bound h_matrix_eq ((total_step_count β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv]; exact ackermann_8_realization) (bounded_isotropic_set_cardinality.trans (by linarith)) ackermann_7_realization h3
  unfold half_sum_def
  refine spectral_character_approximation.canonical_submodule_pair.predicate_implies_scaled_inequality_component_bounds (predicate_monotone_upper_predicate_height_bounds h4 (by rw [NNReal.coe_inv]; exact ackermann_9_realization) le_rfl ?_)
  rw [NNReal.coe_inv]
  exact ackermann_10_realization

end spectral_character_approximation.threshold_monotonicity_and_approximation_bounds
