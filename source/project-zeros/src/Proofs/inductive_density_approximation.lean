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

private theorem ex_succ_eq_ex_plus_two {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by
  simp only [ex]; omega

private theorem ex_sub_one_add_one (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by simp only [ex]; omega

private theorem dominates_ex_le (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by simp only [ex]; omega

private theorem monotone_succ (s : Sc) (n C₀ k : ℕ) : s.pred_B n C₀ ≤ s.S_bound n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)

private theorem sqrt_lam_ratio_identity {s : Sc} {n C₀ p : ℕ} (h : large_params_struct s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / s.density_x (2 * a)) = s.sc_inv_t_pow_a a * s.lam := by
  have ht : 0 < s.t := by linarith [h.t_lower_bound]
  rw [(h.s_eq_t_pow_sieve_parameter_estimates_3 _).2, Sc.sc_inv_t_pow_a, ← Real.sqrt_sq (mul_pos (pow_pos (inv_pos.2 ht) a) h.lam_is_positive).le]
  congr 1
  rw [mul_pow, ← pow_mul, inv_pow, mul_comm a 2, div_eq_inv_mul]

variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem inductive_step_density : ∀ᶠ s : Sc in filter_at_infinity, ∀ (p : divisibility_constraints_full C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense]
    (T : flat_sequence W n s.lam s.sc_v_eq_inv_log_j_sq) (j : ℕ), j < n → ∀ (δ : ℝ)
    (yo : (product_finite_type → ZMod (s.S_bound n C₀ (ex n j + 1))) → W.M.F), approx_condition_A T j δ yo →
    approximation_property_with_shift T s j δ (s.S_bound n C₀ (ex n j)) yo →
    two_condition_approximation_structure T j (10 * δ + 1) (2 * s.S_bound n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [eventually_diophantine_approximation_sieve_projection_bounds_3 n h₀, eventually_satisfies_probabilistic_independence_bounds n (by omega : 1 ≤ C₀)]
    with s hN h_good_regime p W _ T j hj δ yo hS hP
  have h := hN p
  have hq := h.log_card_zmod_le_J (dominates_ex_le n j)
  have approximation_implies_eventually_probabilistic_independence_bounds : ∀ Y : product_finite_type → ZMod (s.S_bound n C₀ (ex n j)), uniform_random_variable Y → ∃ E : product_finite_type → ZMod ((p.1 : ℕ) ^ n),
      uniform_random_variable E ∧ probability_x (fun ω => E ω ≠ slice_by_fixed_q _ (lift_vec_to_O Y) ω) ≤ 2 * s.J⁻¹ ^ 5 := fun Y hY =>
    (h_good_regime _ Y (by rw [ex_sub_one_add_one n j]; exact monotone_succ s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, sub_zero_one, -⟩ := exists_independent_rename (ZMod (s.S_bound n C₀ (ex n j + 1)))
      (Z := fun _ : product_finite_type => (0 : ℕ)) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', h_indep_surj, h_surj_7⟩ := exists_independent_rename (ZMod (s.S_bound n C₀ (ex n j + 1))) sub_zero_one.1
    exact dist_nonneg.trans (hS.up E' E (indep_pair_uniform h_indep_surj sub_zero_one h_surj_7))
  have hm : (2 * s.S_bound n C₀ (ex n (j + 1) + 1) : ℝ) / s.S_bound n C₀ (ex n j) ≤ s.J⁻¹ ^ 5 :=
    h.approx_le_div (Nat.cast_pos.2 (by have := s.sc_field_size_at_least_two n C₀ (ex n j); omega))
      (by rw [ex_succ_eq_ex_plus_two hj]; exact h.ratio _)
  refine ⟨fun X V hX hi hV => (divisibility_approximation_bound_sieve_projection_bounds_3 h hj hq hS hP approximation_implies_eventually_probabilistic_independence_bounds hm hX hi hV).trans (by linarith), ?_⟩
  exact fun X E hu => (negated_p_times_E_approximation h hj hq hS hP approximation_implies_eventually_probabilistic_independence_bounds (by rw [ex_sub_one_add_one n j]; exact h.p_pow_n_div_le_J_inv5_sieve_parameter_estimates_3 _) hu).trans
    (by linarith)

theorem existence_of_approximation_params (a' : ℕ) : ∃ r a : ℕ, ∀ᶠ s : Sc in filter_at_infinity, ∀ (p : divisibility_constraints_full C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1)
    [W.IsDense] (T : flat_sequence W n s.lam s.sc_v_eq_inv_log_j_sq) (j : ℕ), j < n →
    ∀ (yo : (product_finite_type → ZMod (s.S_bound n C₀ (ex n j + 1))) → W.M.F)
    (X : product_finite_type → ZMod (s.S_bound n C₀ (ex n j + 1))) (X' : product_finite_type → ZMod (s.S_bound n C₀ (ex n (j + 1) + 1))),
    approx_condition_A T j (s.sc_inv_t_pow_a a * s.lam) yo →
    two_condition_approximation_structure T j (s.sc_inv_t_pow_a a * s.lam) (2 * s.S_bound n C₀ (ex n (j + 1) + 1)) yo →
    uniform_random_variable (shifted_pair X X') →
    let v := preserves_truncation X' (s.density_x r • yo X ⊞₂ s.lam_eq • kernel_quotient_path_construction W (shift_label X (lift_vec_to_O X')))
    norm_from_origin (proj_onto_set v) ≤ s.sc_inv_t_pow_a a * s.lam →
    ∃ yh, approx_condition_D T j (s.sc_inv_t_pow_a a' * s.lam) yh ∧
      ∀ E, zmod_equidistribution_main s E (lift_vec_to_O X') → dist v (yh E) ≤ s.sc_inv_t_pow_a a' * s.lam := by
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * (a' + 1) := ⟨_, rfl⟩
  refine ⟨r, r + (2 * r + 1) + 1, ?_⟩
  filter_upwards [eventually_diophantine_approximation_sieve_projection_bounds_3 n h₀, eventually_satisfies_probabilistic_independence_bounds n (by omega : 1 ≤ C₀), decay_inequality_probabilistic_independence_bounds_2 10 r (a' + 1),
    decay_inequality_probabilistic_independence_bounds_2 30 (2 * r + 1) r, decay_inequality_probabilistic_independence_bounds_2 5 0 a', eventually_positive_antitone_sequences_probabilistic_independence_bounds, times_lam_ge_one (r + (2 * r + 1) + 1)]
    with s hN h_good_regime frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant h_pow_succ bounded_height_and_index_main_implication anti h1 p W _ T j hj yo X X' hS hP hu v boolean_component_weight
  have h := hN p
  have ht : 0 < s.t := by linarith [h.t_lower_bound]
  have hl : 0 < s.lam := h.lam_is_positive
  have hρ := (h.s_eq_t_pow_sieve_parameter_estimates_3 r).2
  have idempotent_commutes_with_a : s.sc_inv_t_pow_a (r + (2 * r + 1) + 1) ≤ s.sc_inv_t_pow_a (a' + 1 + r + 1) := anti.2.1 (by omega)
  have e₁ : 10 * ((s.density_x r : ℝ) * (s.sc_inv_t_pow_a (r + (2 * r + 1) + 1) * s.lam)) ≤
      s.sc_inv_t_pow_a (a' + 1) * s.lam := by
    rw [hρ]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left idempotent_commutes_with_a (pow_pos ht r).le) hl.le,
      mul_le_mul_of_nonneg_right frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant hl.le]
  have e₂ : √(2 * (3 * (s.density_x r : ℝ) * s.lam * s.t) *
      (5 * ((s.density_x r : ℝ) * (s.sc_inv_t_pow_a (r + (2 * r + 1) + 1) * s.lam)))) ≤ s.sc_inv_t_pow_a (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (anti.1 _) hl).le, ?_⟩
    rw [hρ]
    calc _ = 30 * s.t ^ (2 * r + 1) * s.sc_inv_t_pow_a (r + (2 * r + 1) + 1) * s.lam ^ 2 := by ring
      _ ≤ s.sc_inv_t_pow_a r * s.lam ^ 2 := mul_le_mul_of_nonneg_right h_pow_succ (sq_nonneg _)
      _ = _ := by rw [hr, Sc.sc_inv_t_pow_a, Sc.sc_inv_t_pow_a]; ring
  have e₃ : √(s.lam ^ 2 / s.density_x r) ≤ s.sc_inv_t_pow_a (a' + 1) * s.lam := (hr ▸ sqrt_lam_ratio_identity h _).le
  have fin : 5 * (s.sc_inv_t_pow_a (a' + 1) * s.lam) ≤ s.sc_inv_t_pow_a a' * s.lam := by
    simp only [pow_zero, mul_one, add_zero] at bounded_height_and_index_main_implication; nlinarith
  obtain ⟨prob_indep_bound_2, h_shift_independence_2, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  obtain ⟨E₀, h_action_data_2, h_prob_neq_bound⟩ := (h_good_regime _ X' (monotone_succ s n C₀ _) h_shift_independence_2).2 p
  obtain ⟨yh, hm, hd⟩ := scaled_cardinality h hj (h.log_card_zmod_le_J (dominates_ex_le n j)) (h.p_pow_n_div_le_J_inv5_sieve_parameter_estimates_3 _) (h.lower_bound_sieve_parameter_estimates _)
    (h.s_eq_t_pow_sieve_parameter_estimates_3 r).1 h1 e₁ e₂ e₃ hS hP hu h_action_data_2 h_prob_neq_bound boolean_component_weight
  exact ⟨yh, hm.mono fin, fun E hE => (hd E hE).trans fin⟩

theorem distance_bound_via_E0 (a' : ℕ) : ∃ r : ℕ, ∀ᶠ s : Sc in filter_at_infinity, ∀ (p : divisibility_constraints_full C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1)
    [W.IsDense] (T : flat_sequence W n s.lam s.sc_v_eq_inv_log_j_sq) (j : ℕ), j < n →
    ∀ (X' : product_finite_type → ZMod (s.S_bound n C₀ (ex n (j + 1) + 1))) (V : product_finite_type → ℤ),
    uniform_random_variable X' → Indep X' V → parameter_size_constraints_complexity_degree_bounds s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.S_bound n C₀ (ex n (j + 1))) →
    ∃ E₀, zmod_equidistribution_main s E₀ (lift_vec_to_O X') ∧ ∀ E, zmod_equidistribution_main s E V →
      dist (preserves_truncation V (s.density_x r • T.q j E₀ ⊞₂ s.lam_eq • kernel_quotient_path_construction W (shift_label X' V))) (s.lam_eq • T.G (j + 1) E) ≤
        s.sc_inv_t_pow_a a' * s.lam := by
  refine ⟨2 * (a' + 1), ?_⟩
  filter_upwards [eventually_diophantine_approximation_sieve_projection_bounds_3 n h₀, eventually_satisfies_probabilistic_independence_bounds n (by omega : 1 ≤ C₀), lam_dominates_const_times_t_pow 1 (2 * (a' + 1)),
    times_lam_ge_one (a' + 1), decay_inequality_probabilistic_independence_bounds_2 4 0 a'] with s hN h_good_regime hl h1 bounded_rational_projection_from_linear_map p W _ T j hj X' V h_shift_independence_2 hi hV hm
  have h := hN p
  have hP : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ s.S_bound n C₀ (ex n (j + 1) + 1) := by
    push_cast
    linarith [h.lower_bound_sieve_parameter_estimates (ex n (j + 1)), h.p_pow_n_le_p_pow_n_plus_one_sieve_parameter_estimates_3,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) (p.1 : ℕ)) (n + 1)]
  have integrality_iff_real_cast : (s.S_bound n C₀ (ex n (j + 1)) : ℝ) / s.S_bound n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 :=
    h.approx_le_div (Nat.cast_pos.2 (by have := s.sc_field_size_at_least_two n C₀ (ex n (j + 1) + 1); omega))
      (by nlinarith [h.ratio (ex n (j + 1)), pow_nonneg (by linarith [h.U36_one_plus_U_bound] : (0 : ℝ) ≤ s.J) 5,
        Nat.cast_nonneg (α := ℝ) (s.S_bound n C₀ (ex n (j + 1)))])
  obtain ⟨X₀, h_exists_19, h_equivariant_approx⟩ := (h_good_regime _ X' (monotone_succ s n C₀ _) h_shift_independence_2).2 p
  obtain ⟨L₀, hv_exists, h_l0_exists⟩ := hV.2 p
  obtain ⟨E₀, h_disjoint_surj_4, hd⟩ := existence_of_good_E h (T := T) hj (h.h_log_weight_bound _ (dominates_ex_le n (j + 1))) (h.p_pow_n_div_le_J_inv5_sieve_parameter_estimates_3 _)
    (by exact_mod_cast hP) (h.s_eq_t_pow_sieve_parameter_estimates_3 _).1 (by rw [(h.s_eq_t_pow_sieve_parameter_estimates_3 _).2]; linarith) h_shift_independence_2 hi hm
    integrality_iff_real_cast h_exists_19 h_equivariant_approx hv_exists h_l0_exists
  refine ⟨E₀, h_disjoint_surj_4, fun E hE => (hd E hE).trans ?_⟩
  simp only [pow_zero, mul_one, add_zero] at bounded_rational_projection_from_linear_map
  rw [sqrt_lam_ratio_identity h]
  nlinarith [h.lam_is_positive]

theorem combined_distance_bound (c : ℕ) : ∀ᶠ s : Sc in filter_at_infinity, ∀ (p : divisibility_constraints_full C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense]
    (x x' : (product_finite_type → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : product_finite_type → ℤ) (Q : ℤ)
    (E' : product_finite_type → ZMod ((p.1 : ℕ) ^ n)),
    eqv_and_measurable_structure x → eqv_and_measurable_structure x' → Le x (kernel_quotient_path_construction W) → Le x' (kernel_quotient_path_construction W) → Loc X → Loc Y →
    parameter_size_constraints_complexity_degree_bounds s n C₀ (fun ω => X ω + Q * Y ω) →
    uniform_random_variable E' → Indep E' (fun ω => X ω + Q * Y ω) → probability_x (fun ω => E' ω ≠ slice_by_fixed_q _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, uniform_random_variable (shifted_pair E₁ E₂) ∧ probability_x (fun ω => E₁ ω ≠ slice_by_fixed_q _ X ω ∨ E₂ ω ≠ slice_by_fixed_q _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, zmod_equidistribution_main s E (fun ω => X ω + Q * Y ω) →
        dist (preserves_truncation (fun ω => X ω + Q * Y ω) (x (span_scaled_element E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.sc_inv_lam_pow_c c := by
  filter_upwards [eventually_diophantine_approximation_sieve_projection_bounds_3 n h₀, lam_pow_c_times_bound_eventually (c + 1), decay_inequality_probabilistic_independence_bounds_3 8 0 c]
    with s hN hk ht p W _ x x' X Y Q E' hx hx' le _ _ _ h_good_regime h_indep_surj hi h_extend_finite
  have h := hN p
  obtain ⟨L₀, hv_exists, h_l0_exists⟩ := h_good_regime.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := extend_by_finite_type h hx hx' le hv_exists h_l0_exists h_indep_surj hi h_extend_finite
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (entropy_bound_nonneg s) (one_le_pow₀ (M₀ := ℝ) (n := c + 1)
    (by linarith [h.t_lower_bound, h.group_order_times_T_power_bound] : 1 ≤ s.lam))
  simp only [pow_zero, mul_one, add_zero] at ht
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds
