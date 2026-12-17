module
public import Proofs.periodicity_main_result
public import Proofs.iterated_deriv_poly
public import Proofs.weierstrass_p_analyticity
public import Proofs.lattice_period_quadratic
public import Proofs.cauchy_derivative_bound
public import Proofs.root_of_unity_norm_bound
public import Proofs.periodic_lattice_shift
public import Proofs.periodicity_helpers
public import Proofs.lattice_avoidance_factorization
public import Proofs.period_pair_nonzero
public import Proofs.exponential_sum_bounds_2
public import Proofs.period_pair_bounds
public import Proofs.period_pair_lattice_2

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain

open Real period_pair_main_theorem

namespace exponential_bounds

private lemma power_bound_from_l_fifteen {l T : ℝ} (hl : 10 ^ 8 ≤ l) (hT : l ^ 15 ≤ T) :
    192 * l ^ 9 ≤ T ∧ 10 ^ 8 * l ≤ T := by
  have h1 : 1 ≤ l := by linarith
  have reduction_coordinate_height_dichotomy : (192 : ℝ) ≤ l ^ 6 := by
    calc (192 : ℝ) ≤ (10 ^ 8) ^ 6 := by norm_num
      _ ≤ l ^ 6 := by gcongr
  have one_minus_s_sq : (10 : ℝ) ^ 8 ≤ l ^ 14 := le_trans hl (le_self_pow₀ h1 (by norm_num))
  have h0 : 0 ≤ l := by linarith
  refine ⟨?_, ?_⟩
  · calc 192 * l ^ 9 ≤ l ^ 6 * l ^ 9 := by gcongr
      _ = l ^ 15 := by ring
      _ ≤ T := hT
  · calc 10 ^ 8 * l ≤ l ^ 14 * l := by gcongr
      _ = l ^ 15 := by ring
      _ ≤ T := hT

private lemma exp_bound_from_p_le_exp {p T : ℕ} {l : ℝ} (intertwining_structured_decomposition_partition_3 : (p : ℝ) ≤ exp (l / 100)) (h_cd_positive : T ≤ p ^ 2) :
    (T : ℝ) ≤ exp (l / 50) := by
  calc (T : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast h_cd_positive
    _ ≤ exp (l / 100) ^ 2 := by gcongr
    _ = exp (l / 50) := by rw [← Real.exp_nat_mul]; ring_nf

private lemma exp_x_plus_one_le_exp_x_plus_one {x : ℝ} (hx : 0 ≤ x) : exp x + 1 ≤ exp (x + 1) := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : 1 ≤ exp x := Real.one_le_exp hx
  rw [Real.exp_add]
  nlinarith

private lemma exp_bound_exponential_bounds {p N T : ℕ} {l w : ℝ} (hl : 10 ^ 8 ≤ l) (hw : 0 < w)
    (hwl : w⁻¹ ≤ exp (l / 100)) (intertwining_structured_decomposition_partition_3 : (p : ℝ) ≤ exp (l / 100)) (h_intro_37 : N ≤ p ^ 4)
    (hT : l ^ 15 ≤ T) : error_bound_expression_period_pair_main_theorem p N T l w ≤ exp (302 * T) := by
  obtain ⟨-, h_u_exists⟩ := power_bound_from_l_fifteen hl hT
  have nonneg_eight_m0 : (p : ℝ) ^ 4 ≤ exp (l / 25) := by
    calc (p : ℝ) ^ 4 ≤ exp (l / 100) ^ 4 := by gcongr
      _ = exp (l / 25) := by rw [← Real.exp_nat_mul]; ring_nf
  have hN : (N : ℝ) ≤ exp (l / 25) := le_trans (by exact_mod_cast h_intro_37) nonneg_eight_m0
  have h_submodule_pow_le : (p : ℝ) / w ≤ exp (l / 50) := by
    rw [div_eq_mul_inv]
    calc (p : ℝ) * w⁻¹ ≤ exp (l / 100) * exp (l / 100) := by gcongr
      _ = exp (l / 50) := by rw [← Real.exp_add]; ring_nf
  have h_ramsey_bound : (2 : ℝ) ^ T ≤ exp T := by
    have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ T ≤ exp 1 ^ T := by gcongr
      _ = exp T := by rw [← Real.exp_nat_mul]; ring_nf
  have hQ : 0 ≤ l / 25 + (l / 25 + T + l) + 2 * (2 * (l / 50) + 150 * l * (l ^ 7) ^ 2) := by
    have : 0 ≤ l := by linarith
    positivity
  unfold error_bound_expression_period_pair_main_theorem
  calc (p : ℝ) ^ 4 * (N * 2 ^ T * exp l) * ((p / w) ^ 2 * exp (150 * l * (l ^ 7) ^ 2)) ^ 2 + 1
      ≤ exp (l / 25) * (exp (l / 25) * exp T * exp l) *
          (exp (l / 50) ^ 2 * exp (150 * l * (l ^ 7) ^ 2)) ^ 2 + 1 := by gcongr
    _ = exp (l / 25 + (l / 25 + T + l) + 2 * (2 * (l / 50) + 150 * l * (l ^ 7) ^ 2)) + 1 := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
        congr 2
    _ ≤ exp (l / 25 + (l / 25 + T + l) + 2 * (2 * (l / 50) + 150 * l * (l ^ 7) ^ 2) + 1) :=
        exp_x_plus_one_le_exp_x_plus_one hQ
    _ ≤ exp (302 * T) := by
        apply Real.exp_le_exp.mpr
        have e : 150 * l * (l ^ 7) ^ 2 = 150 * l ^ 15 := by ring
        rw [e]
        nlinarith

private lemma two_sided_bound_exponential_bounds {l : ℝ} {T : ℕ} (hl : 1 ≤ l) (hT : 3 ≤ (T : ℝ)) :
    (frequency_count l T : ℝ) ≤ 3 * T ∧ 2 * (l ^ 2 * T) ≤ frequency_count l T * l ^ 7 := by
  have h_last_bound_2 : 0 < l := by linarith
  have hx0 : 0 ≤ l ^ 2 * T / l ^ 7 := by positivity
  have h_prod_ne_zero : l ^ 2 * T / l ^ 7 ≤ T := by
    rw [div_le_iff₀ (by positivity)]
    have : l ^ 2 ≤ l ^ 7 := pow_le_pow_right₀ hl (by norm_num)
    have valuation_subring_integral_2 : (0 : ℝ) ≤ T := by linarith
    nlinarith
  have hc := Nat.ceil_lt_add_one hx0
  have hc' := Nat.le_ceil (l ^ 2 * T / l ^ 7)
  unfold frequency_count
  push_cast
  refine ⟨by linarith, ?_⟩
  have e : l ^ 2 * T / l ^ 7 * l ^ 7 = l ^ 2 * T := div_mul_cancel₀ _ (by positivity)
  have h7 : 0 ≤ l ^ 7 := by positivity
  nlinarith

private lemma exp_neg_bound_exponential_bounds {p N T : ℕ} {l w : ℝ} (hl : 10 ^ 8 ≤ l) (hw : 0 < w)
    (hwl : w⁻¹ ≤ exp (l / 100)) (intertwining_structured_decomposition_partition_3 : (p : ℝ) ≤ exp (l / 100)) (h_intro_37 : N ≤ p ^ 4)
    (hT : l ^ 15 ≤ T) : total_error_bound_period_pair_main_theorem p N T l w ≤ exp (-(3 / 2 * (l ^ 2 * T))) := by
  obtain ⟨-, h_u_exists⟩ := power_bound_from_l_fifteen hl hT
  have implies_chain_step : (3 : ℝ) ≤ T := by nlinarith
  obtain ⟨hn3, hnl⟩ := two_sided_bound_exponential_bounds (by linarith : (1 : ℝ) ≤ l) implies_chain_step
  have hM := exp_bound_exponential_bounds hl hw hwl intertwining_structured_decomposition_partition_3 h_intro_37 hT
  have omega1_relation : 0 ≤ error_bound_expression_period_pair_main_theorem p N T l w := by unfold error_bound_expression_period_pair_main_theorem; positivity
  have h_one_le_t_pow : (T : ℝ) ≤ exp T := by linarith [Real.add_one_le_exp (T : ℝ)]
  have exp_lower_bound : (1800 : ℝ) ≤ exp T := by linarith [Real.add_one_le_exp (T : ℝ)]
  have linear_le_tower : (610 : ℝ) ≤ l ^ 2 := by nlinarith
  have valuation_subring_integral_2 : (0 : ℝ) ≤ T := by linarith
  have hpi : 3 * (2 * (l ^ 2 * T)) ≤ π * frequency_count l T * l ^ 7 := by
    have := Real.pi_gt_three
    have h0 : 0 ≤ 2 * (l ^ 2 * T) := by positivity
    nlinarith
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ frequency_count l T := by positivity
  have t1 : 5 * ((2 * T : ℕ) : ℝ) * (60 * frequency_count l T * exp (-(3 * l ^ 2 * T))) ≤
      exp (3 * T - 3 * (l ^ 2 * T)) := by
    push_cast
    calc 5 * (2 * (T : ℝ)) * (60 * frequency_count l T * exp (-(3 * l ^ 2 * T)))
        ≤ 5 * (2 * T) * (60 * (3 * T) * exp (-(3 * l ^ 2 * T))) := by gcongr
      _ = 1800 * T * T * exp (-(3 * l ^ 2 * T)) := by ring
      _ ≤ exp T * exp T * exp T * exp (-(3 * l ^ 2 * T)) := by gcongr
      _ = exp (3 * T - 3 * (l ^ 2 * T)) := by simp only [← Real.exp_add]; ring_nf
  have t2 : 5 * ((2 * T : ℕ) : ℝ) * (30 * error_bound_expression_period_pair_main_theorem p N T l w *
      exp (-π * frequency_count l T * l ^ 7)) ≤ exp (304 * T - 6 * (l ^ 2 * T)) := by
    push_cast
    have exp_t_lower_bound : (300 : ℝ) ≤ exp T := by linarith
    have he : exp (-π * frequency_count l T * l ^ 7) ≤ exp (-(6 * (l ^ 2 * T))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc 5 * (2 * (T : ℝ)) * (30 * error_bound_expression_period_pair_main_theorem p N T l w * exp (-π * frequency_count l T * l ^ 7))
        = 300 * T * error_bound_expression_period_pair_main_theorem p N T l w * exp (-π * frequency_count l T * l ^ 7) := by ring
      _ ≤ exp T * exp T * exp (302 * T) * exp (-(6 * (l ^ 2 * T))) := by gcongr
      _ = exp (304 * T - 6 * (l ^ 2 * T)) := by simp only [← Real.exp_add]; ring_nf
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : 4 * error_bound_expression_period_pair_main_theorem p N T l w * exp (-l ^ 2) ^ (2 * T) ≤
      exp (303 * T - 2 * (l ^ 2 * T)) := by
    have h4 : (4 : ℝ) ≤ exp T := by linarith
    calc 4 * error_bound_expression_period_pair_main_theorem p N T l w * exp (-l ^ 2) ^ (2 * T)
        ≤ exp T * exp (302 * T) * exp (-l ^ 2) ^ (2 * T) := by gcongr
      _ = exp (303 * T - 2 * (l ^ 2 * T)) := by
        rw [← Real.exp_nat_mul]; simp only [← Real.exp_add]; push_cast; ring_nf
  have e1 : exp (3 * T - 3 * (l ^ 2 * T)) ≤ exp (304 * T - 2 * (l ^ 2 * T)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have e2 : exp (304 * T - 6 * (l ^ 2 * T)) ≤ exp (304 * T - 2 * (l ^ 2 * T)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have eval_rename_sum_inr_eq_aeval_map : exp (303 * T - 2 * (l ^ 2 * T)) ≤ exp (304 * T - 2 * (l ^ 2 * T)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h3 : (3 : ℝ) ≤ exp T := by linarith
  unfold total_error_bound_period_pair_main_theorem
  calc 5 * ((2 * T : ℕ) : ℝ) * (60 * frequency_count l T * exp (-(3 * l ^ 2 * T)) +
        30 * error_bound_expression_period_pair_main_theorem p N T l w * exp (-π * frequency_count l T * l ^ 7)) +
        4 * error_bound_expression_period_pair_main_theorem p N T l w * exp (-l ^ 2) ^ (2 * T)
      ≤ 3 * exp (304 * T - 2 * (l ^ 2 * T)) := by rw [mul_add]; linarith
    _ ≤ exp T * exp (304 * T - 2 * (l ^ 2 * T)) := by gcongr
    _ = exp (305 * T - 2 * (l ^ 2 * T)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ exp (-(3 / 2 * (l ^ 2 * T))) := Real.exp_le_exp.mpr (by nlinarith)

private theorem factorial_sum_bound_helper : factorial_sum_bound := by
  intro p N T l w hp hl hw hwl intertwining_structured_decomposition_partition_3 h_u_exists h_cd_positive h_intro_37
  obtain ⟨h_scale_bound, h_l_in_t_2⟩ := power_bound_from_l_fifteen hl h_u_exists
  have h_one_le_t_pow := exp_bound_from_p_le_exp intertwining_structured_decomposition_partition_3 h_cd_positive
  have h_last_bound_2 : 0 < l := by linarith
  have implies_chain_step : (3 : ℝ) ≤ T := by nlinarith
  have valuation_subring_integral_2 : (0 : ℝ) < T := by linarith
  obtain ⟨hn3, -⟩ := two_sided_bound_exponential_bounds (by linarith : (1 : ℝ) ≤ l) implies_chain_step
  have exp_nilpotent_intertiner : 3 * exp (l / 50) ≤ exp (l ^ 2) := by
    have h3 : (3 : ℝ) ≤ exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    calc 3 * exp (l / 50) ≤ exp 2 * exp (l / 50) := by gcongr
      _ = exp (2 + l / 50) := (Real.exp_add _ _).symm
      _ ≤ exp (l ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  refine ⟨?_, ?_, ?_⟩
  · have hn : (0 : ℝ) < frequency_count l T := by unfold frequency_count; positivity
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hn (by linarith)
  · rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.add_one_le_exp (l ^ 2)])
  · intro k hk
    have hE := exp_neg_bound_exponential_bounds hl hw hwl intertwining_structured_decomposition_partition_3 h_intro_37 h_u_exists
    have h_e_eq_zero : 0 ≤ total_error_bound_period_pair_main_theorem p N T l w := by
      unfold total_error_bound_period_pair_main_theorem error_bound_expression_period_pair_main_theorem; positivity
    have h_length_bound_4 : k ≤ T := hk.le
    have hfac : (k.factorial : ℝ) ≤ exp (T * (l / 50)) := by
      have h1 : k.factorial ≤ T ^ T := le_trans (Nat.factorial_le_pow k)
        (le_trans (Nat.pow_le_pow_left h_length_bound_4 k) (Nat.pow_le_pow_right (by omega) h_length_bound_4))
      calc (k.factorial : ℝ) ≤ (T : ℝ) ^ T := by exact_mod_cast h1
        _ ≤ exp (l / 50) ^ T := by gcongr
        _ = exp (T * (l / 50)) := by rw [← Real.exp_nat_mul]
    have h_inverse_bound_2 : (0 : ℝ) < 8 * l := by positivity
    have hσ : exp (-(T : ℝ)) ≤ ((8 * l) ^ (-(12 * l * l ^ 7))) ^ 2 := by
      rw [Real.rpow_def_of_pos h_inverse_bound_2, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have nonvanishing_log_representation : Real.log (8 * l) ≤ 8 * l := by
        linarith [Real.log_le_sub_one_of_pos h_inverse_bound_2]
      have z_sub_x_ne_zero : 0 ≤ 12 * l * l ^ 7 := by positivity
      have hm : Real.log (8 * l) * (12 * l * l ^ 7) ≤ 8 * l * (12 * l * l ^ 7) := by gcongr
      have e : 8 * l * (12 * l * l ^ 7) = 96 * l ^ 9 := by ring
      push_cast
      nlinarith
    have hR : exp (-(l ^ 2 + l)) ≤ decay_factor_period_pair_main_theorem p T l := by
      unfold decay_factor_period_pair_main_theorem
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      rw [le_div_iff₀ (by positivity)]
      have h2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have analytic_approx : (T : ℝ) + 1 ≤ exp 1 * exp (l / 50) := by
        nlinarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ l / 50)]
      calc exp (-(l ^ 2 + l)) * (p * (T + 1) * exp (l / 100))
          ≤ exp (-(l ^ 2 + l)) * (exp (l / 100) * (exp 1 * exp (l / 50)) * exp (l / 100)) := by
            gcongr
        _ = exp (-l ^ 2 + (1 + l / 25 - l)) := by simp only [← Real.exp_add]; ring_nf
        _ ≤ exp (-l ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    have h_intro_var_48 : exp (-((l ^ 2 + l) * T)) ≤ decay_factor_period_pair_main_theorem p T l ^ k := by
      have integral_valued_implies_bounded_denominator : exp (-(l ^ 2 + l)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc exp (-((l ^ 2 + l) * T)) = exp (-(l ^ 2 + l)) ^ T := by
            rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ exp (-(l ^ 2 + l)) ^ k := pow_le_pow_of_le_one (by positivity) integral_valued_implies_bounded_denominator h_length_bound_4
        _ ≤ decay_factor_period_pair_main_theorem p T l ^ k := by gcongr
    have hpos : 0 < ((8 * l) ^ (-(12 * l * l ^ 7))) ^ 2 * decay_factor_period_pair_main_theorem p T l ^ k :=
      lt_of_lt_of_le (by positivity) (mul_le_mul hσ h_intro_var_48 (by positivity) (by positivity))
    rw [div_lt_iff₀ hpos]
    have key : T * (l / 50) - 3 / 2 * (l ^ 2 * T) < -(l ^ 2 * T / 10) - T - (l ^ 2 + l) * T := by
      have h : 0 < 2 / 5 * l ^ 2 - 51 / 50 * l - 1 := by nlinarith
      nlinarith [mul_pos h valuation_subring_integral_2]
    calc (k.factorial : ℝ) * total_error_bound_period_pair_main_theorem p N T l w
        ≤ exp (T * (l / 50)) * exp (-(3 / 2 * (l ^ 2 * T))) :=
          mul_le_mul hfac hE h_e_eq_zero (by positivity)
      _ = exp (T * (l / 50) - 3 / 2 * (l ^ 2 * T)) := by rw [← Real.exp_add]; ring_nf
      _ < exp (-(l ^ 2 * T / 10) - T - (l ^ 2 + l) * T) := Real.exp_lt_exp.mpr key
      _ = exp (-(l ^ 2 * T / 10)) * (exp (-(T : ℝ)) * exp (-((l ^ 2 + l) * T))) := by
          simp only [← Real.exp_add]; ring_nf
      _ ≤ exp (-(l ^ 2 * T / 10)) * (((8 * l) ^ (-(12 * l * l ^ 7))) ^ 2 * decay_factor_period_pair_main_theorem p T l ^ k) := by
          gcongr

end exponential_bounds

theorem chain_to_final_goal_proof : exponential_bounds :=
  main_result_from_hypotheses_period_pair_main_theorem iterated_deriv_directional_alias analyticity_away_from_lattice_period_pair_main_theorem_2
    lattice_avoidance_main cauchy_derivative_bound_period_pair_main_theorem_2 main_bound_implication_holds periodicity_of_G_holds
    main_result_periodicity_implies_combined_properties factorization_from_lattice_avoidance period_pair_main_hypothesis_bundle key_exponential_bound_result
    exponential_bounds.factorial_sum_bound_helper period_pair_main_result_proof main_theorem_period_pair_main_theorem

end valuation_height_bounds_4.main_result_and_hypothesis_chain
