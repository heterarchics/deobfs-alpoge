module
public import Proofs.admissibility_rescaling
public import Proofs.admissible_witness_existence
public import Proofs.sieve_constant_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.smooth_number_approximation.scaled_parameter_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

private def scale_parameters_by_four (sc : sieve_parameter_context) (hG : 4 * sc.T ≤ sc.G) (he : sc.e ≤ ((4 * sc.T) ^ 6)⁻¹)
    (hτ : sc.τ ≤ (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4) : sieve_parameter_context where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ 6)⁻¹
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  scaled_component_has := sc.scaled_component_has
  n_at_least_one := sc.n_at_least_one
  log_bound_34 := sc.log_bound_34.trans (by linarith [sc.sc_T_lower_bound])
  sc_T_lower_bound := by linarith [sc.sc_T_lower_bound]
  t_upper_bound := hG
  chain_edge_lengths_positive := by have := sc.sc_T_lower_bound; positivity
  linear_log_cubic_bound := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.sc_T_lower_bound]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by norm_num))
  tau_positive_2 := sc.tau_positive_2
  tau_le_bound_2 := hτ
  scale_bound := by
    have h_min_spec : 0 ≤ sc.G := by linarith [sc.sc_T_lower_bound, sc.t_upper_bound]
    refine le_trans (pow_le_pow_left₀ (by have := sc.sc_T_lower_bound; positivity) ?_ 20) sc.scale_bound
    exact div_le_div_of_nonneg_left h_min_spec sc.chain_edge_lengths_positive he

private theorem monotone_in_T {c j : ℕ} {sc : sieve_parameter_context} {g : Parameters} {T'' : ℝ} (hW : integral_section_main c sc g sc.T)
    (h_indep_family_2 : sc.T ≤ T'') (house_pow_le_pow_house : T'' ^ j ≤ sc.T ^ c) (hb : (g.β * T'') ^ j ≤ (g.β * sc.T) ^ c) :
    integral_section_main j sc g T'' := by
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := hW
  have valuation_subring_integral : 0 < T'' := by linarith [sc.sc_T_lower_bound]
  refine ⟨h1.trans h_indep_family_2, h2.trans h_indep_family_2, house_pow_le_pow_house.trans h3, hb.trans h4, hb.trans h5, reduction_coordinate_height_dichotomy, fun P hP => ?_, z_sub_x_ne_zero⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ (T'' ^ j)⁻¹ := inv_anti₀ (by positivity) house_pow_le_pow_house
  gcongr

private theorem poly_inequalities_for_x_ge_5 {x : ℝ} (hx : 5 ≤ x) : x ^ 2 + 1 ≤ x ^ 4 ∧ 4 * x ^ 3 + 1 ≤ x ^ 4 := by
  have h2 : 25 ≤ x ^ 2 := by nlinarith
  have h3 : 125 ≤ x ^ 3 := by nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg x)]
  · nlinarith [mul_le_mul_of_nonneg_right hx (by positivity : (0 : ℝ) ≤ x ^ 3)]

set_option maxHeartbeats 800000 in
theorem finite_support_union (hS : uniform_nonempty_property) :
    ∃ c : ℕ, ∀ k : ℕ, c ≤ k →
      ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      diophantine_approximation_triple c sc g q₀ l L m a q →
      ∀ (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹),
      diophantine_approximation_triple k (rescaled_structure sc k hG he) g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], Real.log Q ≤ sc.T / 2 →
      ∀ (Q₀ : ℕ) [NeZero Q₀], Real.log Q₀ ≤ (rescaled_structure sc k hG he).T / 2 →
      ∀ (J : w.field_sieve_data sc Q a) (J₀ : w.field_sieve_data (rescaled_structure sc k hG he) Q₀ a),
      ∃ (S : sieve_parameter_context) (Q₂ : ℕ) (_ : NeZero Q₂), S.T = 4 * sc.T ∧ S.e ≤ (sc.T ^ 6)⁻¹ ∧
        S.τ ≤ (sc.T ^ 12)⁻¹ ∧ 4 * (Q : ℝ) ≤ S.τ * Q₂ ∧ 4 * (Q₀ : ℝ) ≤ S.τ * Q₂ ∧
        (Q₂ : ℝ) ≤ Real.exp S.T ∧ Nonempty (w.field_sieve_data S Q₂ a) ∧ (∃ J' : w.field_sieve_data S Q a, J'.Y = J.Y) ∧
        ∃ J₀' : w.field_sieve_data S Q₀ a, J₀'.Y = J₀.Y := by
  obtain ⟨cH, hH⟩ := existence_of_bound_c_for hS
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 13 * cH + 60 := ⟨_, rfl⟩
  refine ⟨C, ?_⟩
  intro k hk w sc g q₀ l L m a q _ h_set_eq_singleton hG he _ Q _ h_log_eq Q₀ _ h_log_bound_158 J J₀
  obtain ⟨⟨⟨valued_unique_under_divisibility, term_dkpmwk⟩, hW⟩, h_continuous_on_2, -, -, -, -, hm, hst, hle, hon, -, -, -⟩ := h_set_eq_singleton
  have hT := sc.sc_T_lower_bound
  have analytic_approx : 1 ≤ sc.T := by linarith
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans hW.2.2.1
  have beta_in_t : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ analytic_approx
  have hA : 4 * sc.T ≤ sc.T ^ 2 := by nlinarith
  have a_pow_n_minus_one_bound : ∀ j : ℕ, (4 * sc.T) ^ j ≤ sc.T ^ (2 * j) := fun j => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hA j
  have h_continuous_3 : ∀ j : ℕ, j ≤ C → sc.T ^ j ≤ sc.T ^ C := fun j hj => pow_le_pow_right₀ analytic_approx hj
  have h_decay_bound_10 : ∀ j : ℕ, j ≤ C → (g.β * sc.T) ^ j ≤ (g.β * sc.T) ^ C := fun j hj => pow_le_pow_right₀ beta_in_t hj
  have bound_le_t : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ (g.β * sc.T) ^ (13 * cH) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    calc g.β * (4 * sc.T) ^ 6 ≤ g.β * sc.T ^ 12 := mul_le_mul_of_nonneg_left (a_pow_n_minus_one_bound 6) (by linarith)
      _ ≤ g.β ^ 13 * sc.T ^ 13 :=
          mul_le_mul (le_self_pow₀ hβ (by norm_num)) (pow_le_pow_right₀ analytic_approx (by norm_num)) (by positivity)
            (by positivity)
      _ = (g.β * sc.T) ^ 13 := (mul_pow _ _ _).symm
  have h_base_param_eq : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ (g.β * sc.T) ^ C := bound_le_t.trans (h_decay_bound_10 _ (by omega))
  have house_pow_le_pow_house : ((4 * sc.T) ^ 6) ^ cH ≤ sc.T ^ C := by
    rw [← pow_mul]; exact (a_pow_n_minus_one_bound _).trans (h_continuous_3 _ (by omega))
  have he1 : sc.e ≤ 1 := sc.linear_log_cubic_bound.trans (by rw [div_le_one valuation_subring_integral]; linarith)
  have div_mul_cancel_3 : sc.τ ≤ (sc.T ^ C)⁻¹ := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.chain_edge_lengths_positive.le analytic_approx
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le) (h1.trans he1) (by norm_num)
    exact sc.tau_le_bound_2.trans (h2.trans (h1.trans valued_unique_under_divisibility))
  have h_k_pow_six_le : ((4 * sc.T) ^ (k + 1))⁻¹ ≤ ((4 * sc.T) ^ 6)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have bilinear_form_action_on_e_j : sc.e ≤ ((4 * sc.T) ^ 6)⁻¹ := by linarith [sc.chain_edge_lengths_positive]
  have h_tau_in_s : sc.τ ≤ (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4 := by
    have h_pow_inv_eq : (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4 = ((4 * sc.T) ^ 28)⁻¹ := by
      field_simp
    rw [h_pow_inv_eq]
    exact div_mul_cancel_3.trans (inv_anti₀ (by positivity) ((a_pow_n_minus_one_bound 28).trans (h_continuous_3 _ (by omega))))
  have h_implication : 4 * sc.T ≤ sc.G := by linarith
  have hmax : max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) ≤ sc.G := by
    have wronskian_valuation_bounds_2 : 1 ≤ sc.G := by linarith
    refine max_le h_implication ?_
    calc sc.G ^ ((1 : ℝ) / 10) ≤ sc.G ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le wronskian_valuation_bounds_2 (by norm_num)
      _ = sc.G := Real.rpow_one _
  have hx2 : Real.exp (2 * sc.T) = Real.exp sc.T ^ 2 := by
    have := Real.exp_nat_mul sc.T 2; push_cast at this; exact this
  have h_x_le_shift : Real.exp (4 * sc.T) = Real.exp sc.T ^ 4 := by
    have := Real.exp_nat_mul sc.T 4; push_cast at this; exact this
  have hQ : (Q : ℝ) ≤ Real.exp sc.T ^ 2 := by
    have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    rw [← hx2, ← Real.exp_log h_log_height_nonneg_2]
    exact Real.exp_le_exp.2 (by linarith)
  have prod_monic : (Q₀ : ℝ) ≤ Real.exp sc.T ^ 2 := by
    have h_log_height_nonneg_2 : (0 : ℝ) < Q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₀)
    rw [← hx2, ← Real.exp_log h_log_height_nonneg_2]
    exact Real.exp_le_exp.2 (h_log_bound_158.trans (by show 4 * sc.T / 2 ≤ 2 * sc.T; linarith))
  have h_lo_le_one : 1 ≤ sc.lo := (one_le_pow₀ beta_in_t).trans hW.2.2.2.1
  have h_r_bound_le_qy : 1 ≤ sc.Y := h_lo_le_one.trans sc.lo_bounded_by_Y
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
  have h_log_pos_3 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_r_bound_le_qy
  have h_log_y_eq : Real.log sc.Y ≤ sc.T := le_trans (le_mul_of_one_le_left h_log_pos_3 hn1) sc.log_bound_34
  have h_cone_fibration : sc.Y ≤ Real.exp sc.T := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < sc.Y)]; exact Real.exp_le_exp.2 h_log_y_eq
  have h_strict_witness : sc.Y ^ sc.n ≤ Real.exp sc.T := by
    rw [← Real.exp_log (pow_pos (by linarith) _ : (0 : ℝ) < sc.Y ^ sc.n)]
    exact Real.exp_le_exp.2 (by rw [Real.log_pow]; exact sc.log_bound_34)
  have h_mv_eval_eq : g.β ≤ Real.exp sc.T := by
    have : g.β ≤ (g.β * sc.T) ^ C :=
      (le_mul_of_one_le_right (by linarith) analytic_approx).trans (le_self_pow₀ beta_in_t (by omega))
    exact this.trans (hW.2.2.2.1.trans (sc.lo_bounded_by_Y.trans h_cone_fibration))
  have hbx : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Real.exp sc.T :=
    h_base_param_eq.trans (hW.2.2.2.1.trans (sc.lo_bounded_by_Y.trans h_cone_fibration))
  have h_sum_elim : (Real.exp sc.T)⁻¹ ≤ sc.τ := (inv_anti₀ (by linarith) h_mv_eval_eq).trans term_dkpmwk
  have h_pow_five : 5 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  have hxpos : 0 < Real.exp sc.T := Real.exp_pos _
  obtain ⟨h4, h_t_pow⟩ := poly_inequalities_for_x_ge_5 h_pow_five
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂ : ℕ, Q₂ = ⌊Real.exp sc.T ^ 4⌋₊ := ⟨_, rfl⟩
  have q_two_exists : Real.exp sc.T ^ 4 - 1 ≤ Q₂ := by
    rw [hQ₂]; linarith [Nat.lt_floor_add_one (Real.exp sc.T ^ 4)]
  have q2_exists : (Q₂ : ℝ) ≤ Real.exp (4 * sc.T) := by
    rw [hQ₂, h_x_le_shift]; exact Nat.floor_le (by positivity)
  have quadratic_form_bound_2 : 0 < Q₂ := by
    have : (0 : ℝ) < Q₂ := by have := pow_pos hxpos 2; linarith
    exact_mod_cast this
  have h_ne_zero_x : NeZero Q₂ := ⟨quadratic_form_bound_2.ne'⟩
  have v_le_bound_expr : 4 * Real.exp sc.T ^ 2 ≤ sc.τ * Q₂ := by
    have h2 : 4 * Real.exp sc.T ^ 2 ≤ (Real.exp sc.T)⁻¹ * Q₂ := by
      rw [le_inv_mul_iff₀ hxpos]
      have : Real.exp sc.T * (4 * Real.exp sc.T ^ 2) = 4 * Real.exp sc.T ^ 3 := by ring
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_right h_sum_elim (Nat.cast_nonneg _))
  have h_kappa_prop : sc.Y ^ sc.n * (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Q₂ := by
    have h1 : sc.Y ^ sc.n * (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Real.exp sc.T * Real.exp sc.T :=
      mul_le_mul h_strict_witness hbx (by positivity) (by positivity)
    have : Real.exp sc.T * Real.exp sc.T = Real.exp sc.T ^ 2 := by ring
    linarith
  let S := scale_parameters_by_four sc h_implication bilinear_form_action_on_e_j h_tau_in_s
  have h_indep_family_2 : 4 * sc.T ≤ (4 * sc.T) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
  have h_field_setup_3 : integral_section_main cH sc g ((4 * sc.T) ^ 6) := monotone_in_T hW (by linarith) house_pow_le_pow_house h_base_param_eq
  have h_tau : integral_section_main cH S g ((4 * sc.T) ^ 6) := h_field_setup_3
  have h_gamma_bound_3 : decreasing_truncated_sequence_prop sc.n a := ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  have h_compat_4 : Nonempty (w.field_sieve_data S Q₂ a) :=
    hH w S g ((4 * sc.T) ^ 6) h_indep_family_2 le_rfl h_tau (h_base_param_eq.trans h_continuous_on_2) (div_mul_cancel_3.trans (inv_anti₀ (by positivity) house_pow_le_pow_house)) term_dkpmwk
      a Q₂ h_gamma_bound_3 hon hle h_kappa_prop q2_exists
  obtain ⟨J', hJ'⟩ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w J (sc' := S) rfl rfl rfl rfl (show sc.T ≤ 4 * sc.T by linarith)
    bilinear_form_action_on_e_j le_rfl le_rfl J.hat
  obtain ⟨J₀', h_log_inequality_4⟩ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w J₀ (sc' := S) rfl rfl rfl rfl (le_refl (4 * sc.T)) h_k_pow_six_le hmax le_rfl
    J₀.hat
  refine ⟨S, Q₂, inferInstance, rfl, ?_, ?_, ?_, ?_, q2_exists, h_compat_4, ⟨J', hJ'⟩, J₀', h_log_inequality_4⟩
  · show ((4 * sc.T) ^ 6)⁻¹ ≤ (sc.T ^ 6)⁻¹
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ valuation_subring_integral.le (by linarith) 6)
  · show sc.τ ≤ (sc.T ^ 12)⁻¹
    exact div_mul_cancel_3.trans (inv_anti₀ (by positivity) (h_continuous_3 _ (by omega)))
  · show 4 * (Q : ℝ) ≤ sc.τ * Q₂
    linarith
  · show 4 * (Q₀ : ℝ) ≤ sc.τ * Q₂
    linarith

end spectral_character_approximation.smooth_number_approximation.scaled_parameter_existence
