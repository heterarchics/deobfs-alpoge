module
public import Proofs.spectral_frame_parameters
public import Proofs.real_inequality_chain
public import Proofs.analytic_poly_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.crt_frame_approximation.cost_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation

def entropy_bound_term (T S Hx : ℝ) : ℝ :=
  S ^ 10 * (20 * Real.sqrt Hx * (1 + Real.log (Real.sqrt Hx / (1 / (4 * T * S ^ 10)))))

def scaled_sqrt_bound_cost_bounds (S Hx : ℝ) : ℝ := S ^ 10 * (2000 * (Real.sqrt Hx + 1))

def total_cost_expression (group_action_orbit_separation T S M β n z t L D W ε frame_param epsilon_param_4 o R : ℝ) : ℝ :=
  D - (W - L * (2 * M * β / z ^ 2 + M * β / S ^ 2 + ε * Real.sqrt M * t * Real.sqrt (3 * z * M))) +
    t * L * (frame_param + epsilon_param_4 ^ 2 / (2 * S ^ 10)) + group_action_orbit_separation * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) +
    scaled_sqrt_bound_cost_bounds S (3 * z * M) +
    2000 * (R + entropy_bound_term T S (3 * z * M) + 4) * Real.log (32 * (R + entropy_bound_term T S (3 * z * M) + 4) * T)

theorem main_cost_upper_bound_cost_bounds (group_action_orbit_separation : ℝ) (orbit_separation_2 : 0 < group_action_orbit_separation) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ),
    approx_condition_D c sc g S z → ∀ (σ : Type) [Fintype σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ),
    Frame c sc g S z N a q Ω → 0 < Fintype.card σ →
    ∀ (R D o ε L W frame_param epsilon_param_4 : ℝ), 1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ →
      0 ≤ ε → ε ≤ 1 → 0 ≤ L → L ≤ 2 * z → 0 ≤ W →
      frame_param ≤ 100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T +
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) →
      0 ≤ epsilon_param_4 → epsilon_param_4 ≤ Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) +
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) →
      2 * (R + entropy_bound_term sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 4) ≤ 4 * sc.T ^ 2 ∧
      2 * (R + entropy_bound_term sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 4) + 1 ≤
        2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ∧
      total_cost_expression group_action_orbit_separation sc.T S ((Fintype.card σ * N : ℕ) : ℝ) g.β sc.n z (scaling_factor_spectral_character_approximation sc g) L D W ε frame_param epsilon_param_4 o R ≤
        2 * g.β * sc.T ∧
      total_cost_expression group_action_orbit_separation sc.T S ((Fintype.card σ * N : ℕ) : ℝ) g.β sc.n z (scaling_factor_spectral_character_approximation sc g) L D W ε frame_param epsilon_param_4 o R ≤
        D - W + ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) := by
  refine ⟨10 ^ 6 + ⌈group_action_orbit_separation⌉₊ + 40, fun c hc sc g S z h_card_bound_14 σ _ N a q Ω hF hcard R D o ε L W frame_param epsilon_param_4 hR1 hRT hD0 h_valuation_bound_13
    h_o_nonneg ho hε0 epsilon_minus_one_mem l_pos hL hW h_inner_bound_6 h_pos_10 h_strict_witness => ?_⟩
  obtain ⟨⟨-, -⟩, h_extra_27⟩ := h_card_bound_14.beta_T_bounds
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h_weight_bound_12 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ analytic_approx
  have h_t_pow_le_beta : sc.T ^ c ≤ g.β := h_extra_27.2.2.1
  have beta_ne_zero : 0 < g.β := by linarith
  obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hcard
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
  have hlo : 0 < sc.lo := lt_of_lt_of_le (pow_pos (mul_pos beta_ne_zero (by linarith)) c) h_extra_27.2.2.2.1
  have hY : 0 < sc.Y := lt_of_lt_of_le hlo (le_trans (sc.scaled_component_has P hP).1 (sc.scaled_component_has P hP).2)
  have zero_character_bounded_denominator : (0 : ℝ) < q α :=
    lt_of_lt_of_le (mul_pos (pow_pos hY _) (pow_pos (mul_pos beta_ne_zero (by linarith)) c)) (hF.prime_power_norm_lower_bound α)
  have ext_implies_cohomological_dimension_growth_bound : 0 < q α := by exact_mod_cast zero_character_bounded_denominator
  have sym_implies : (1 : ℝ) ≤ Ω α := by exact_mod_cast Nat.pos_of_dvd_of_pos (hF.h_dvd_q α) ext_implies_cohomological_dimension_growth_bound
  have h_witness_7 : sc.T ^ c ≤ q α := le_trans (le_mul_of_one_le_right (by positivity) sym_implies) (hF.frame_bound_2 α)
  have h_log_ge_one_5 : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9, sc.sc_T_lower_bound]
  have coeff_complex_height_bound : (c : ℝ) ≤ z := by
    calc (c : ℝ) ≤ c * Real.log sc.T := le_mul_of_one_le_right (by positivity) h_log_ge_one_5
      _ = Real.log (sc.T ^ c) := (Real.log_pow sc.T c).symm
      _ ≤ Real.log (q α) := Real.log_le_log (by positivity) h_witness_7
      _ ≤ z := hF.log_q_le_t α
  have hcR : ((10 ^ 6 + ⌈group_action_orbit_separation⌉₊ + 40 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
  push_cast at hcR
  have h_zeta_nonzero : (10 : ℝ) ^ 6 ≤ z := by linarith [(Nat.cast_nonneg ⌈group_action_orbit_separation⌉₊ : (0 : ℝ) ≤ ⌈group_action_orbit_separation⌉₊)]
  have h_witness_3 : z ≤ S := h_card_bound_14.kappa_z_bound
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hST : S ^ 40 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ hS1 (by omega)) h_card_bound_14.s_bound_t
  have h_bound_122 : sc.T ^ 4 ≤ g.β := le_trans (pow_le_pow_right₀ analytic_approx (by omega)) h_t_pow_le_beta
  have hCS : group_action_orbit_separation ≤ S := by linarith [Nat.le_ceil group_action_orbit_separation]
  set M : ℝ := ((Fintype.card σ * N : ℕ) : ℝ) with hM
  have h_card_eq_degree : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hcard
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hF.n_at_least_eight
  have hM1 : 1 ≤ M := by rw [hM]; push_cast; exact one_le_mul_of_one_le_of_one_le h_card_eq_degree hN1
  have h_le_submodule : M ≤ S * sc.T ^ (1 / 10 : ℝ) := by
    rw [hM]; push_cast
    exact mul_le_mul hF.card_le hF.lattice_norm_exp_bound (Nat.cast_nonneg _) (by linarith)
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
  have hnz : (sc.n : ℝ) ≤ z := h_card_bound_14.n_le_two_en
  have height_of_finite_family_nonneg : 0 ≤ scaling_factor_spectral_character_approximation sc g := by unfold scaling_factor_spectral_character_approximation; positivity
  have ht : scaling_factor_spectral_character_approximation sc g ≤ 2 * sc.n * g.β := by
    unfold scaling_factor_spectral_character_approximation
    have := mul_le_mul_of_nonneg_left h_card_bound_14.exp_neg_keta_le_three_pow (by positivity : (0 : ℝ) ≤ sc.n * g.β)
    linarith
  obtain ⟨h_inequality_result, h1, h2⟩ := real_inequality_chain_2.real_inequality_chain h_zeta_nonzero h_witness_3 hST hM1 h_le_submodule hR1 hRT
  have h4 := analytic_inequality.mixed_bound_B_plus (C := group_action_orbit_separation) (D := D) (frame_param := frame_param) orbit_separation_2 hCS h_zeta_nonzero h_witness_3 hST h_bound_122 hM1 hn1 hnz height_of_finite_family_nonneg ht
    l_pos hL hW hε0 epsilon_minus_one_mem h_o_nonneg ho h_inner_bound_6 h_pos_10 h_strict_witness hR1 h_inequality_result h1
  have h_a4_ne_zero : total_cost_expression group_action_orbit_separation sc.T S M g.β sc.n z (scaling_factor_spectral_character_approximation sc g) L D W ε frame_param epsilon_param_4 o R ≤
      D - W + M * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) := h4
  refine ⟨h1, h2, ?_, h_a4_ne_zero⟩
  set x : ℝ := sc.T ^ (1 / 10 : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have height_bounds_5 : x ^ 10 = sc.T := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have alg_dep_matroid_closure : S ^ 4 ≤ x := by
    refine (pow_le_pow_iff_left₀ (by positivity) hx0 (by norm_num : (10 : ℕ) ≠ 0)).1 ?_
    rw [height_bounds_5, ← pow_mul]; exact hST
  have s_four_nonneg : (10 : ℝ) ^ 24 ≤ S ^ 4 := by
    calc (10 : ℝ) ^ 24 = ((10 : ℝ) ^ 6) ^ 4 := by norm_num
      _ ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hx1 : 21 ≤ x := by linarith
  have commutator_in_r : 20 * ε * sc.n * z ^ 2 + 9 / z ≤ 21 * S ^ 3 := by
    have coordinate_satisfies_H : 9 / z ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have epsilon_bound : ε * sc.n * z ^ 2 ≤ S ^ 3 := by
      calc ε * sc.n * z ^ 2 ≤ 1 * z * z ^ 2 := by gcongr
        _ = z ^ 3 := by ring
        _ ≤ S ^ 3 := pow_le_pow_left₀ (by linarith) h_witness_3 3
    linarith [one_le_pow₀ (n := 3) hS1]
  have hMb : M * (20 * ε * sc.n * z ^ 2 + 9 / z) ≤ sc.T := by
    calc M * (20 * ε * sc.n * z ^ 2 + 9 / z) ≤ (S * x) * (21 * S ^ 3) :=
          mul_le_mul h_le_submodule commutator_in_r (by positivity) (by positivity)
      _ = 21 * S ^ 4 * x := by ring
      _ ≤ x * x * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul hx1 alg_dep_matroid_closure (by positivity) hx0) hx0
      _ ≤ x ^ 10 := by
          have : x * x * x = x ^ 3 := by ring
          rw [this]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = sc.T := height_bounds_5
  have hb := mul_le_mul_of_nonneg_left hMb beta_ne_zero.le
  have he : M * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) = g.β * (M * (20 * ε * sc.n * z ^ 2 + 9 / z)) := by ring
  linarith

end spectral_character_approximation.crt_frame_approximation.cost_bounds
