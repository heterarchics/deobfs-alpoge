module

public import Proofs.equidistribution_box_approximation
import Proofs.sieve_approximation
import Proofs.local_approx_distance
import Proofs.sieve_projection_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space sieve_projection_bounds

private theorem ex_succ_decomposition {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by
  simp only [ex]; omega

private theorem ex_positive (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by simp only [ex]; omega

private theorem ex_plus_one_le_2n_plus_51 (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by simp only [ex]; omega

private theorem le_succ_probabilistic_independence_bounds (s : Sc) (n C₀ k : ℕ) : s.lift_to_extended_index n C₀ ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)

private theorem sqrt_lambda_identity {s : Sc} {n C₀ p : ℕ} (h : automorphic_data_axioms s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / s.t_pow_r_eq (2 * a)) = s.scaled_lambda a * s.lam := by
  have ht : 0 < s.t := by linarith [h.t_lower_bound]
  rw [(h.rho_ge_one _).2, Sc.scaled_lambda, ← Real.sqrt_sq (mul_pos (pow_pos (inv_pos.2 ht) a) h.lam_pos_parameter_bounds_inequalities).le]
  congr 1
  rw [mul_pow, ← pow_mul, inv_pow, mul_comm a 2, div_eq_inv_mul]

variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem inductive_step_density : ∀ᶠ s : Sc in good_filter, ∀ (p : product_dimension_structure C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense]
    (T : flat_sequence W n s.lam s.inv_sq) (j : ℕ), j < n → ∀ (δ : ℝ)
    (yo : (saturation_set → ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1))) → W.M.F), approx_condition_A T j δ yo →
    equivariant_projection T s j δ (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j)) yo →
    two_condition_approximation_structure T j (10 * δ + 1) (2 * s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [eventual_polynomial_bound n h₀, eventually_X_satisfies_property n (by omega : 1 ≤ C₀)]
    with s hN h_good_regime p W _ T j hj δ yo hS hP
  have h := hN p
  have hq := h.log_card_zmod_le_J (ex_plus_one_le_2n_plus_51 n j)
  have nilpotent_vector_in_span : ∀ Y : saturation_set → ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j)), proper_analytic_action_data Y → ∃ E : saturation_set → ZMod ((p.1 : ℕ) ^ n),
      proper_analytic_action_data E ∧ probability_x (fun ω => E ω ≠ real_span_lie _ (inv_apply_2 Y) ω) ≤ 2 * s.J⁻¹ ^ 5 := fun Y hY =>
    (h_good_regime _ Y (by rw [ex_positive n j]; exact le_succ_probabilistic_independence_bounds s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, sub_zero_one, -⟩ := integer_module_rank_bound (ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1)))
      (Z := fun _ : saturation_set => (0 : ℕ)) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', h_indep_surj, h_surj_6⟩ := integer_module_rank_bound (ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1))) sub_zero_one.1
    exact dist_nonneg.trans (hS.up E' E (lin_indep_pair_nonzero h_indep_surj sub_zero_one h_surj_6))
  have hm : (2 * s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1) : ℝ) / s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j) ≤ s.J⁻¹ ^ 5 :=
    h.approx_le_div (Nat.cast_pos.2 (by have := s.sc_field_size_at_least_two n C₀ (ex n j); omega))
      (by rw [ex_succ_decomposition hj]; exact h.ratio _)
  refine ⟨fun X V hX hi hV => (divisibility_approximation_bound_sieve_projection_bounds_3 h hj hq hS hP nilpotent_vector_in_span hm hX hi hV).trans (by linarith), ?_⟩
  exact fun X E hu => (negation_shift_approximation h hj hq hS hP nilpotent_vector_in_span (by rw [ex_positive n j]; exact h.ratio_upper_bound_by_inverse_fifth _) hu).trans
    (by linarith)

theorem existence_of_approximation_params (a' : ℕ) : ∃ r a : ℕ, ∀ᶠ s : Sc in good_filter, ∀ (p : product_dimension_structure C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1)
    [W.IsDense] (T : flat_sequence W n s.lam s.inv_sq) (j : ℕ), j < n →
    ∀ (yo : (saturation_set → ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1))) → W.M.F)
    (X : saturation_set → ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j + 1))) (X' : saturation_set → ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1))),
    approx_condition_A T j (s.scaled_lambda a * s.lam) yo →
    two_condition_approximation_structure T j (s.scaled_lambda a * s.lam) (2 * s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1)) yo →
    proper_analytic_action_data (pair_height_add X X') →
    let v := preserves_truncation X' (s.t_pow_r_eq r • yo X ⊞₂ s.lam_eq • gamma_condition W (coprimality_of_Z_up X (inv_apply_2 X')))
    p_adic_norm_formula (proj_onto_set v) ≤ s.scaled_lambda a * s.lam →
    ∃ yh, approx_condition_D T j (s.scaled_lambda a' * s.lam) yh ∧
      ∀ E, zmod_equidistribution_main s E (inv_apply_2 X') → dist v (yh E) ≤ s.scaled_lambda a' * s.lam := by
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * (a' + 1) := ⟨_, rfl⟩
  refine ⟨r, r + (2 * r + 1) + 1, ?_⟩
  filter_upwards [eventual_polynomial_bound n h₀, eventually_X_satisfies_property n (by omega : 1 ≤ C₀), eventually_t_power_bound 10 r (a' + 1),
    eventually_t_power_bound 30 (2 * r + 1) r, eventually_t_power_bound 5 0 a', g_and_w_positive_antitone, times_lam_ge_one (r + (2 * r + 1) + 1)]
    with s hN h_good_regime frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant h_pow_succ bounded_height_and_index_main_implication anti h1 p W _ T j hj yo X X' hS hP hu v boolean_component_weight
  have h := hN p
  have ht : 0 < s.t := by linarith [h.t_lower_bound]
  have hl : 0 < s.lam := h.lam_pos_parameter_bounds_inequalities
  have hρ := (h.rho_ge_one r).2
  have idempotent_commutes_with_a : s.scaled_lambda (r + (2 * r + 1) + 1) ≤ s.scaled_lambda (a' + 1 + r + 1) := anti.2.1 (by omega)
  have e₁ : 10 * ((s.t_pow_r_eq r : ℝ) * (s.scaled_lambda (r + (2 * r + 1) + 1) * s.lam)) ≤
      s.scaled_lambda (a' + 1) * s.lam := by
    rw [hρ]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left idempotent_commutes_with_a (pow_pos ht r).le) hl.le,
      mul_le_mul_of_nonneg_right frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant hl.le]
  have e₂ : √(2 * (3 * (s.t_pow_r_eq r : ℝ) * s.lam * s.t) *
      (5 * ((s.t_pow_r_eq r : ℝ) * (s.scaled_lambda (r + (2 * r + 1) + 1) * s.lam)))) ≤ s.scaled_lambda (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (anti.1 _) hl).le, ?_⟩
    rw [hρ]
    calc _ = 30 * s.t ^ (2 * r + 1) * s.scaled_lambda (r + (2 * r + 1) + 1) * s.lam ^ 2 := by ring
      _ ≤ s.scaled_lambda r * s.lam ^ 2 := mul_le_mul_of_nonneg_right h_pow_succ (sq_nonneg _)
      _ = _ := by rw [hr, Sc.scaled_lambda, Sc.scaled_lambda]; ring
  have e₃ : √(s.lam ^ 2 / s.t_pow_r_eq r) ≤ s.scaled_lambda (a' + 1) * s.lam := (hr ▸ sqrt_lambda_identity h _).le
  have fin : 5 * (s.scaled_lambda (a' + 1) * s.lam) ≤ s.scaled_lambda a' * s.lam := by
    simp only [pow_zero, mul_one, add_zero] at bounded_height_and_index_main_implication; nlinarith
  obtain ⟨prob_indep_bound, h_shift_independence, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  obtain ⟨E₀, h_action_data, h_prob_neq_bound⟩ := (h_good_regime _ X' (le_succ_probabilistic_independence_bounds s n C₀ _) h_shift_independence).2 p
  obtain ⟨yh, hm, hd⟩ := scaled_cardinality h hj (h.log_card_zmod_le_J (ex_plus_one_le_2n_plus_51 n j)) (h.ratio_upper_bound_by_inverse_fifth _) (h.lower_bound_by_scaled_power _)
    (h.rho_ge_one r).1 h1 e₁ e₂ e₃ hS hP hu h_action_data h_prob_neq_bound boolean_component_weight
  exact ⟨yh, hm.mono fin, fun E hE => (hd E hE).trans fin⟩

theorem distance_bound_via_E0 (a' : ℕ) : ∃ r : ℕ, ∀ᶠ s : Sc in good_filter, ∀ (p : product_dimension_structure C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1)
    [W.IsDense] (T : flat_sequence W n s.lam s.inv_sq) (j : ℕ), j < n →
    ∀ (X' : saturation_set → ZMod (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1))) (V : saturation_set → ℤ),
    proper_analytic_action_data X' → Indep X' V → parameter_size_constraints_complexity_degree_bounds s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1))) →
    ∃ E₀, zmod_equidistribution_main s E₀ (inv_apply_2 X') ∧ ∀ E, zmod_equidistribution_main s E V →
      dist (preserves_truncation V (s.t_pow_r_eq r • T.q j E₀ ⊞₂ s.lam_eq • gamma_condition W (coprimality_of_Z_up X' V))) (s.lam_eq • T.G (j + 1) E) ≤
        s.scaled_lambda a' * s.lam := by
  refine ⟨2 * (a' + 1), ?_⟩
  filter_upwards [eventual_polynomial_bound n h₀, eventually_X_satisfies_property n (by omega : 1 ≤ C₀), aeval_bind1_substitution_eq 1 (2 * (a' + 1)),
    times_lam_ge_one (a' + 1), eventually_t_power_bound 4 0 a'] with s hN h_good_regime hl h1 eventually_property_c_at_top p W _ T j hj X' V h_shift_independence hi hV hm
  have h := hN p
  have hP : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1) := by
    push_cast
    linarith [h.lower_bound_by_scaled_power (ex n (j + 1)), h.power_monotone_in_exponent_sieve_parameter_estimates,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) (p.1 : ℕ)) (n + 1)]
  have integrality_iff_real_cast : (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1)) : ℝ) / s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 :=
    h.approx_le_div (Nat.cast_pos.2 (by have := s.sc_field_size_at_least_two n C₀ (ex n (j + 1) + 1); omega))
      (by nlinarith [h.ratio (ex n (j + 1)), pow_nonneg (by linarith [h.U36_one_plus_U_bound] : (0 : ℝ) ≤ s.J) 5,
        Nat.cast_nonneg (α := ℝ) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n (j + 1)))])
  obtain ⟨X₀, h_exists_26, h_equivariant_approx⟩ := (h_good_regime _ X' (le_succ_probabilistic_independence_bounds s n C₀ _) h_shift_independence).2 p
  obtain ⟨L₀, hv_exists, h_l0_exists⟩ := hV.2 p
  obtain ⟨E₀, h_disjoint_surj_3, hd⟩ := step_2a5_reduction h (T := T) hj (h.h_log_weight_bound _ (ex_plus_one_le_2n_plus_51 n (j + 1))) (h.ratio_upper_bound_by_inverse_fifth _)
    (by exact_mod_cast hP) (h.rho_ge_one _).1 (by rw [(h.rho_ge_one _).2]; linarith) h_shift_independence hi hm
    integrality_iff_real_cast h_exists_26 h_equivariant_approx hv_exists h_l0_exists
  refine ⟨E₀, h_disjoint_surj_3, fun E hE => (hd E hE).trans ?_⟩
  simp only [pow_zero, mul_one, add_zero] at eventually_property_c_at_top
  rw [sqrt_lambda_identity h]
  nlinarith [h.lam_pos_parameter_bounds_inequalities]

theorem combined_distance_bound (c : ℕ) : ∀ᶠ s : Sc in good_filter, ∀ (p : product_dimension_structure C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense]
    (x x' : (saturation_set → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : saturation_set → ℤ) (Q : ℤ)
    (E' : saturation_set → ZMod ((p.1 : ℕ) ^ n)),
    eqv_and_measurable_structure x → eqv_and_measurable_structure x' → Le x (gamma_condition W) → Le x' (gamma_condition W) → Loc X → Loc Y →
    parameter_size_constraints_complexity_degree_bounds s n C₀ (fun ω => X ω + Q * Y ω) →
    proper_analytic_action_data E' → Indep E' (fun ω => X ω + Q * Y ω) → probability_x (fun ω => E' ω ≠ real_span_lie _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, proper_analytic_action_data (pair_height_add E₁ E₂) ∧ probability_x (fun ω => E₁ ω ≠ real_span_lie _ X ω ∨ E₂ ω ≠ real_span_lie _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, zmod_equidistribution_main s E (fun ω => X ω + Q * Y ω) →
        dist (preserves_truncation (fun ω => X ω + Q * Y ω) (x (height_inv_real_le_two E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.sc_inv_lam_pow_c c := by
  filter_upwards [eventual_polynomial_bound n h₀, relation_kappa_a (c + 1), c_lam_pow_b_w_succ_le_w 8 0 c]
    with s hN hk ht p W _ x x' X Y Q E' hx hx' le _ _ _ h_good_regime h_indep_surj hi h_extend_finite
  have h := hN p
  obtain ⟨L₀, hv_exists, h_l0_exists⟩ := h_good_regime.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := bound_two_a h hx hx' le hv_exists h_l0_exists h_indep_surj hi h_extend_finite
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (entropy_bound_nonneg s) (one_le_pow₀ (M₀ := ℝ) (n := c + 1)
    (by linarith [h.t_lower_bound, h.group_order_times_T_power_bound] : 1 ≤ s.lam))
  simp only [pow_zero, mul_one, add_zero] at ht
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds
