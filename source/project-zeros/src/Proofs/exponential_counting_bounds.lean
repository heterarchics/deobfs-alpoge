module
public import Proofs.sieve_weighted_measure

@[expose] public section

noncomputable section

namespace spectral_character_approximation.normalization_structure.cone_construction_equidistribution.exponential_counting_bounds

open additive_combinatorics_sieve

theorem nat_le_theta_pow_exponential_counting_bounds {Θ : ℝ} (hΘ : 2 ≤ Θ) (k : ℕ) : (k : ℝ) ≤ Θ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ Θ ^ k := one_le_pow₀ (by linarith)
    rw [pow_succ]
    push_cast
    nlinarith

theorem power_bound_by_exponential_exponential_counting_bounds {Θ x s : ℝ} {a n : ℕ} (hΘ : 1 ≤ Θ) (hx0 : 0 ≤ x) (hx : x ≤ Θ ^ a)
    (hn : (n : ℝ) ≤ s) : x ^ n ≤ Θ ^ ((a : ℝ) * s) := by
  calc x ^ n ≤ (Θ ^ a) ^ n := pow_le_pow_left₀ hx0 hx n
    _ = Θ ^ ((a : ℝ) * n) := by rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul]
    _ ≤ Θ ^ ((a : ℝ) * s) :=
      Real.rpow_le_rpow_of_exponent_le hΘ (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg a))

theorem exp_le_theta_pow_theta {Θ T : ℝ} (hΘ : 100 ≤ Θ) (hT : T ≤ Real.exp Θ) : T ≤ Θ ^ Θ := by
  have busemann_bundle_factor : 0 < Θ := by linarith
  have nonvanishing_log_representation : 1 ≤ Real.log Θ := by
    rw [Real.le_log_iff_exp_le busemann_bundle_factor]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  rw [Real.rpow_def_of_pos busemann_bundle_factor]
  calc T ≤ Real.exp Θ := hT
    _ ≤ Real.exp (Real.log Θ * Θ) := Real.exp_le_exp.mpr (by nlinarith)

theorem power_bound_t_to_k {Θ T : ℝ} (hΘ : 0 ≤ Θ) (valuation_subring_integral : 0 ≤ T) (hT : T ≤ Θ ^ Θ) (k : ℕ) :
    T ^ k ≤ Θ ^ ((k : ℝ) * Θ) := by
  calc T ^ k ≤ (Θ ^ Θ) ^ k := pow_le_pow_left₀ valuation_subring_integral hT k
    _ = Θ ^ ((k : ℝ) * Θ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hΘ, mul_comm (k : ℝ)]

theorem counting_bound_pair {C extend_graph_with_multiplicities pi_form_sum c m κ : ℕ} (hc : (4 * C + 6) * extend_graph_with_multiplicities + 2 * C + 2 * pi_form_sum ≤ c) {sc : sieve_parameter_context} {Θ ε : ℝ}
    (hΘ : 100 ≤ Θ) (hε : ε = Θ ^ (-(C : ℝ))) (hm : (m : ℝ) ≤ Θ) (hκ : (κ : ℝ) ≤ 2 * Θ ^ (2 * C))
    (exp_lower_bound : sc.T ≤ Real.exp Θ) {N₁ q' : ℕ} (hN₁ : Θ ^ ((c : ℝ) * Θ) ≤ N₁)
    (hq' : (N₁ : ℝ) * Θ ^ ((c : ℝ) * Θ) ≤ q') :
    ((extend_graph_with_multiplicities : ℝ) / ε) ^ (2 * m) * sc.T ^ pi_form_sum ≤ N₁ ∧
      (N₁ : ℝ) * (extend_graph_with_multiplicities : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * extend_graph_with_multiplicities) * sc.T ^ (2 * pi_form_sum) ≤ q' := by
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have busemann_bundle_factor : 0 < Θ := by linarith
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have mf_height_exponent_bound : 2 ≤ Θ := by linarith
  have valuation_subring_integral : 0 ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h_sieve_bound_2 : sc.T ≤ Θ ^ Θ := exp_le_theta_pow_theta hΘ exp_lower_bound
  have hc' : ((4 * C + 6) * extend_graph_with_multiplicities + 2 * C + 2 * pi_form_sum : ℝ) ≤ c := by exact_mod_cast hc
  have valuation_compat_3 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have extend_zero_x : (0 : ℝ) ≤ extend_graph_with_multiplicities := Nat.cast_nonneg extend_graph_with_multiplicities
  have pi_form_sum_nonneg : (0 : ℝ) ≤ pi_form_sum := Nat.cast_nonneg pi_form_sum
  have extend_graph_bound : (extend_graph_with_multiplicities : ℝ) ≤ Θ ^ extend_graph_with_multiplicities := nat_le_theta_pow_exponential_counting_bounds mf_height_exponent_bound extend_graph_with_multiplicities
  constructor
  · have log_height_division_bound : (extend_graph_with_multiplicities : ℝ) / ε = extend_graph_with_multiplicities * Θ ^ C := by
      rw [hε, Real.rpow_neg h_cast_nonneg_4, div_inv_eq_mul, Real.rpow_natCast]
    have h_poly_coeff_nonneg : 0 ≤ (extend_graph_with_multiplicities : ℝ) / ε := by rw [log_height_division_bound]; positivity
    have hA : (extend_graph_with_multiplicities : ℝ) / ε ≤ Θ ^ (C + extend_graph_with_multiplicities) := by
      rw [log_height_division_bound, pow_add, mul_comm (Θ ^ C)]
      exact mul_le_mul_of_nonneg_right extend_graph_bound (by positivity)
    have h1 : ((extend_graph_with_multiplicities : ℝ) / ε) ^ (2 * m) ≤ Θ ^ (((C + extend_graph_with_multiplicities : ℕ) : ℝ) * (2 * Θ)) :=
      power_bound_by_exponential_exponential_counting_bounds h_defect_lower_bound h_poly_coeff_nonneg hA (by push_cast; linarith)
    have h2 : sc.T ^ pi_form_sum ≤ Θ ^ ((pi_form_sum : ℝ) * Θ) := power_bound_t_to_k h_cast_nonneg_4 valuation_subring_integral h_sieve_bound_2 pi_form_sum
    have h_j_bound_2 : 2 * (C : ℝ) + 2 * extend_graph_with_multiplicities + pi_form_sum ≤ c := by nlinarith [mul_nonneg valuation_compat_3 extend_zero_x]
    have exp_nilpotent_intertiner : ((C + extend_graph_with_multiplicities : ℕ) : ℝ) * (2 * Θ) + pi_form_sum * Θ ≤ c * Θ := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 h_j_bound_2) h_cast_nonneg_4]
    calc ((extend_graph_with_multiplicities : ℝ) / ε) ^ (2 * m) * sc.T ^ pi_form_sum
        ≤ Θ ^ (((C + extend_graph_with_multiplicities : ℕ) : ℝ) * (2 * Θ)) * Θ ^ ((pi_form_sum : ℝ) * Θ) :=
          mul_le_mul h1 h2 (pow_nonneg valuation_subring_integral _) (Real.rpow_nonneg h_cast_nonneg_4 _)
      _ = Θ ^ (((C + extend_graph_with_multiplicities : ℕ) : ℝ) * (2 * Θ) + pi_form_sum * Θ) := (Real.rpow_add busemann_bundle_factor _ _).symm
      _ ≤ Θ ^ ((c : ℝ) * Θ) := Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound exp_nilpotent_intertiner
      _ ≤ N₁ := hN₁
  · have h_card_le_m : (κ : ℝ) * m ≤ Θ ^ (2 * C + 2) := by
      have hP : 0 ≤ Θ ^ (2 * C) := by positivity
      have h := mul_le_mul hκ hm (Nat.cast_nonneg m) (by positivity)
      have h' : 2 * Θ ^ (2 * C) * Θ ≤ Θ ^ (2 * C + 2) := by
        rw [pow_succ, pow_succ]
        nlinarith [mul_nonneg hP h_cast_nonneg_4]
      linarith
    have g1 : (extend_graph_with_multiplicities : ℝ) ^ (2 * m) ≤ Θ ^ ((extend_graph_with_multiplicities : ℝ) * (2 * Θ)) :=
      power_bound_by_exponential_exponential_counting_bounds h_defect_lower_bound extend_zero_x extend_graph_bound (by push_cast; linarith)
    have g2 : ((κ : ℝ) * m) ^ (2 * extend_graph_with_multiplicities) ≤ Θ ^ (((2 * C + 2 : ℕ) : ℝ) * (2 * extend_graph_with_multiplicities)) :=
      power_bound_by_exponential_exponential_counting_bounds h_defect_lower_bound (by positivity) h_card_le_m (by norm_num)
    have eta2_over_eta3_cubed : sc.T ^ (2 * pi_form_sum) ≤ Θ ^ (((2 * pi_form_sum : ℕ) : ℝ) * Θ) :=
      power_bound_t_to_k h_cast_nonneg_4 valuation_subring_integral h_sieve_bound_2 _
    have h_j_bound_2 : (4 * C + 6) * (extend_graph_with_multiplicities : ℝ) + 2 * pi_form_sum ≤ c := by linarith
    have exp_nilpotent_intertiner : (extend_graph_with_multiplicities : ℝ) * (2 * Θ) + ((2 * C + 2 : ℕ) : ℝ) * (2 * extend_graph_with_multiplicities) + ((2 * pi_form_sum : ℕ) : ℝ) * Θ
        ≤ c * Θ := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 h_j_bound_2) h_cast_nonneg_4,
        mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * C + 4) extend_zero_x) (sub_nonneg.2 h_defect_lower_bound)]
    have hB : (extend_graph_with_multiplicities : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * extend_graph_with_multiplicities) * sc.T ^ (2 * pi_form_sum)
        ≤ Θ ^ ((c : ℝ) * Θ) := by
      calc (extend_graph_with_multiplicities : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * extend_graph_with_multiplicities) * sc.T ^ (2 * pi_form_sum)
          ≤ Θ ^ ((extend_graph_with_multiplicities : ℝ) * (2 * Θ)) * Θ ^ (((2 * C + 2 : ℕ) : ℝ) * (2 * extend_graph_with_multiplicities))
              * Θ ^ (((2 * pi_form_sum : ℕ) : ℝ) * Θ) :=
            mul_le_mul (mul_le_mul g1 g2 (by positivity) (Real.rpow_nonneg h_cast_nonneg_4 _)) eta2_over_eta3_cubed
              (pow_nonneg valuation_subring_integral _) (mul_nonneg (Real.rpow_nonneg h_cast_nonneg_4 _) (Real.rpow_nonneg h_cast_nonneg_4 _))
        _ = Θ ^ ((extend_graph_with_multiplicities : ℝ) * (2 * Θ) + ((2 * C + 2 : ℕ) : ℝ) * (2 * extend_graph_with_multiplicities)
              + ((2 * pi_form_sum : ℕ) : ℝ) * Θ) := by
            rw [Real.rpow_add busemann_bundle_factor, Real.rpow_add busemann_bundle_factor]
        _ ≤ Θ ^ ((c : ℝ) * Θ) := Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound exp_nilpotent_intertiner
    calc (N₁ : ℝ) * (extend_graph_with_multiplicities : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * extend_graph_with_multiplicities) * sc.T ^ (2 * pi_form_sum)
        = N₁ * ((extend_graph_with_multiplicities : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * extend_graph_with_multiplicities) * sc.T ^ (2 * pi_form_sum)) := by ring
      _ ≤ N₁ * Θ ^ ((c : ℝ) * Θ) := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
      _ ≤ q' := hq'

end spectral_character_approximation.normalization_structure.cone_construction_equidistribution.exponential_counting_bounds

end
