module
public import Proofs.cone_construction_covering
import Proofs.sieve_approximation_bound_3
import Proofs.cone_construction_equidistribution_2
import Proofs.cone_membership_bound
import Proofs.step_function_interval_partition
import Proofs.sieve_radius_smoothness_bounds
import Proofs.spectral_weight_bounds
import Proofs.three_branch_norm_identity
import Proofs.additive_sieve_properties
import Proofs.power_bound_estimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.cone_construction_equidistribution
open spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

private theorem nat_le_theta_pow_cone_construction_equidistribution {Θ : ℝ} (hΘ : 2 ≤ Θ) (x : ℕ) : (x : ℝ) ≤ Θ ^ x :=
  calc (x : ℝ) ≤ 2 ^ x := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ Θ ^ x := pow_le_pow_left₀ (by norm_num) hΘ x

private theorem power_inequality_from_base_bound {Θ T x : ℝ} {c : ℕ} (hΘ : 0 ≤ Θ) (h : Θ ^ c ≤ T) (hx : 0 ≤ x) :
    Θ ^ ((c : ℝ) * x) ≤ T ^ x := by
  rw [Real.rpow_mul hΘ, Real.rpow_natCast]
  exact Real.rpow_le_rpow (pow_nonneg hΘ c) h hx

private theorem negative_power_small {Θ T x : ℝ} {c : ℕ} (hΘ : 0 < Θ) (h : Θ ^ c ≤ T) (hx : 0 ≤ x) :
    T ^ (-x) ≤ Θ ^ (-((c : ℝ) * x)) := by
  have hT : 0 ≤ T := (pow_pos hΘ c).le.trans h
  rw [Real.rpow_neg hT, Real.rpow_neg hΘ.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hΘ _) (power_inequality_from_base_bound hΘ.le h hx)

private theorem monotone_in_threshold_cone_construction_equidistribution {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : approximation_condition_sieve_approximation sc τ' y yp e) (he : e ≤ e') : approximation_condition_sieve_approximation sc τ' y yp e' := by
  intro X hX
  exact prime_weight_structure.weight_exception_sum_bound.mono sc.ω (h X hX) he fun P _ hP E hE h_eval_ne_prob => (hP E hE h_eval_ne_prob).trans he

theorem field_property_cone_construction_equidistribution (hTS : pairing_pattern_structure.main_complexity_bound_statement) (h_diff_implies_strict : additive_combinatorics_sieve.uniform_nonempty_property) : main_construction_existence_cone_construction_equidistribution := by
  obtain ⟨h_sieve_bound_9, poly_unit_derivative⟩ := main_sieve_approximation_bound hTS
  obtain ⟨fixed_field_result, h_main_eq⟩ := exponential_product_inequalities h_diff_implies_strict
  obtain ⟨existence_result, h_approximation_9⟩ := main_existence_theorem_sieve_approximation
  refine ⟨h_sieve_bound_9 + fixed_field_result + existence_result, fun ce hce A => ?_⟩
  obtain ⟨C, int_to_rat_coe, hq⟩ := poly_unit_derivative ce (by omega) (A + 1)
  obtain ⟨c₂, hmo⟩ := h_main_eq ce (int_to_rat_coe + 1)
  set s : ℕ := int_to_rat_coe + c₂ + existence_result + 20 * ce + 729 * A + 20000 with hs
  refine ⟨C, 1000000 * s * s, ?_⟩
  intro w sc g hR zero_le_w_mul_d hG h_omega_tends_zero h_pow_le_17 he Θ r m k hm1 main_conjunction_third_group_holds hrn r_le_theta hΘ h_scaled_bound_le_threshold h_sep hβ hη ϖ i₀ hi₀ h_archimedean_val hϖ f hf hft
  set c : ℕ := 1000000 * s * s with hc
  have hs1 : 1 ≤ s := by omega
  have h_lower_bound_47 : 10000 + 20 * ce ≤ s := by omega
  have eval2_homogeneous_scaling_compatible_embedding_lifting : 1000000 * s ≤ c := Nat.le_mul_of_pos_right _ hs1
  have hss : s * s ≤ c := by
    rw [hc, mul_assoc]
    exact Nat.le_mul_of_pos_left (s * s) (by norm_num)
  have hcs : s ≤ c := le_trans (Nat.le_mul_of_pos_left s (by norm_num)) eval2_homogeneous_scaling_compatible_embedding_lifting
  have cq_ne_zero : (int_to_rat_coe + c₂ + 9) * int_to_rat_coe ≤ c := le_trans (Nat.mul_le_mul (by omega) (by omega)) hss
  have h_det_norm_lower_bound : ∀ a : ℕ, a ≤ s → a * 1000000 ≤ c := fun a ha =>
    le_trans (Nat.mul_le_mul_right _ ha) (by rw [mul_comm]; exact eval2_homogeneous_scaling_compatible_embedding_lifting)
  have h_cell_property : ∀ a : ℕ, a ≤ s → 1000 * a ≤ c := fun a ha =>
    le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_left a (by norm_num : 1000 ≤ 1000000)) (h_det_norm_lower_bound a ha)
  have hle : ∀ a : ℕ, a ≤ s → a ≤ c := fun a ha => le_trans ha hcs
  have hc0 : c ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by omega : 0 < s) hcs)
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have analytic_approx : 1 ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : 0 < sc.T := by linarith
  have house_pow_le_pow_house : ∀ a : ℕ, a ≤ c → Θ ^ a ≤ sc.T := fun a ha => (pow_le_pow_right₀ h_defect_lower_bound ha).trans h_scaled_bound_le_threshold
  have bounded_integral_power_and_root : ∀ a : ℕ, 1000 * a ≤ c → Θ ^ a ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro a ha
    calc Θ ^ a = Θ ^ ((a : ℕ) : ℝ) := (Real.rpow_natCast Θ a).symm
      _ ≤ Θ ^ ((c : ℝ) * (1 / 1000)) := by
          refine Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound ?_
          have : (1000 * a : ℕ) ≤ (c : ℕ) := ha
          have h' : ((1000 * a : ℕ) : ℝ) ≤ c := by exact_mod_cast this
          push_cast at h'
          linarith
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := power_inequality_from_base_bound h_cast_nonneg_4.le h_scaled_bound_le_threshold (by norm_num)
  have theta_cubed_bound : Θ ≤ Θ ^ 3 := le_self_pow₀ h_defect_lower_bound (by norm_num)
  have theta_plus_four_le : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ h_cast_nonneg_4.le
  have mf_height_exponent_bound : 5 * Θ + 4 ≤ Θ ^ 2 := by rw [sq]; linarith
  have one_le_exp_beta : 1 ≤ g.β := by
    have h1 : 1 ≤ sc.T ^ c := one_le_pow₀ analytic_approx
    exact h1.trans zero_le_w_mul_d.2.2.1
  have h_product_ge_one : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := by linarith [sc.sc_T_lower_bound, sc.t_upper_bound]
  have g_powers : ∀ a : ℕ, a ≤ c → sc.G ^ a ≤ sc.ω.Λ := fun a ha => (pow_le_pow_right₀ wronskian_valuation_bounds_2 ha).trans h_pow_le_17
  have h_pow_bound_21 : ∀ a : ℕ, a ≤ c → (g.β * sc.T) ^ a ≤ sc.G := fun a ha => (pow_le_pow_right₀ h_product_ge_one ha).trans hG
  have h_m_le_n_3 : m ≤ r := by omega
  have hrR : (r : ℝ) = m + k := by exact_mod_cast main_conjunction_third_group_holds.symm
  obtain ⟨q, q', N₁, R, iq, h_decomp_bound, iN, J, convexity_majorization_property, hN₁, h_bound_6, approximation_bound_4, hlq, h_suppm_lt_q_prime, trace_zero_x, hR1, valuation_compat⟩ :=
    hmo c (hle _ (by omega)) w sc g (additive_combinatorics_sieve.main_hypothesis_bundle_main_sieve_estimate.mono (by omega) hR) zero_le_w_mul_d hG h_omega_tends_zero h_pow_le_17 he Θ r m k hm1 main_conjunction_third_group_holds hrn r_le_theta hΘ h_scaled_bound_le_threshold h_sep hβ
      hη ϖ i₀ ⌈C * Real.log Θ / g.η⌉₊ hi₀ h_archimedean_val hϖ f hf hft
  haveI := iq
  haveI := h_decomp_bound
  haveI := iN
  have pos_power_term : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_q_prime_pos : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have h_pos_n : (1 : ℝ) ≤ N₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
  have ineq_bound : (1 : ℝ) ≤ Θ ^ (((int_to_rat_coe + 1 : ℕ) : ℝ) * Θ) := Real.one_le_rpow h_defect_lower_bound (by positivity)
  have n1_le_q_2 : (N₁ : ℝ) ≤ q' := le_trans (le_mul_of_one_le_right (by positivity) ineq_bound) h_bound_6
  have q_le_q_prime : (q' : ℝ) ≤ q := by
    refine le_trans ?_ approximation_bound_4
    have h3 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
    have hr1 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h1 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 hr1) t_plus_s1_ne
    calc (q' : ℝ) = q' * 1 := by ring
      _ ≤ q' * (3 ^ r * (r + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
  have h_log_le_q : 0 ≤ Real.log q := Real.log_nonneg pos_power_term
  have h_l_eq_q : Real.log q' ≤ Real.log q := Real.log_le_log (by linarith) q_le_q_prime
  have h_mem_cast : Real.log N₁ ≤ Real.log q := Real.log_le_log (by linarith) (n1_le_q_2.trans q_le_q_prime)
  set Z : ℝ := ((int_to_rat_coe + c₂ + 6 : ℕ) : ℝ) * Θ ^ 3 with one_point_weighted_sum_probabilistic_independence_bounds
  have h_theta_cube_nonneg : 0 ≤ Θ ^ 3 := (pow_pos h_cast_nonneg_4 3).le
  have h_last_result : Θ ^ 3 ≤ Z :=
    le_mul_of_one_le_left h_theta_cube_nonneg (by exact_mod_cast (by omega : 1 ≤ int_to_rat_coe + c₂ + 6))
  have pow_le_pow_bound : Z ≤ Θ ^ (int_to_rat_coe + c₂ + 9) := by
    rw [one_point_weighted_sum_probabilistic_independence_bounds, show int_to_rat_coe + c₂ + 9 = (int_to_rat_coe + c₂ + 6) + 3 by omega, pow_add]
    exact mul_le_mul_of_nonneg_right (nat_le_theta_pow_cone_construction_equidistribution (by linarith) _) h_theta_cube_nonneg
  have log_q_le_z : Real.log q ≤ Z := by
    refine hlq.trans ?_
    rw [one_point_weighted_sum_probabilistic_independence_bounds]
    refine mul_le_mul_of_nonneg_right ?_ h_theta_cube_nonneg
    push_cast
    linarith
  have z_lower_bound_2 : 100 ≤ Z := by linarith
  have hZT : Z ^ 1000000 ≤ sc.T := by
    calc Z ^ 1000000 ≤ (Θ ^ (int_to_rat_coe + c₂ + 9)) ^ 1000000 := pow_le_pow_left₀ (by linarith) pow_le_pow_bound _
      _ = Θ ^ ((int_to_rat_coe + c₂ + 9) * 1000000) := (pow_mul _ _ _).symm
      _ ≤ sc.T := house_pow_le_pow_house _ (h_det_norm_lower_bound _ (by omega))
  have h_log_q_bound : Real.log q ^ int_to_rat_coe ≤ sc.T := by
    calc Real.log q ^ int_to_rat_coe ≤ (Θ ^ (int_to_rat_coe + c₂ + 9)) ^ int_to_rat_coe := pow_le_pow_left₀ h_log_le_q (log_q_le_z.trans pow_le_pow_bound) _
      _ = Θ ^ ((int_to_rat_coe + c₂ + 9) * int_to_rat_coe) := (pow_mul _ _ _).symm
      _ ≤ sc.T := house_pow_le_pow_house _ cq_ne_zero
  have h_log_two_nonneg : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hP := pow_pos h_cast_nonneg_4 (int_to_rat_coe + c₂ + 9)
    have h1 : Real.log q + Real.log q' ≤ Θ ^ (int_to_rat_coe + c₂ + 10) := by
      calc Real.log q + Real.log q' ≤ 2 * Θ ^ (int_to_rat_coe + c₂ + 9) := by linarith
        _ ≤ Θ ^ (int_to_rat_coe + c₂ + 9) * Θ := by
          have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ)      ≤ Θ) hP.le
          linarith
        _ = Θ ^ (int_to_rat_coe + c₂ + 10) := (pow_succ _ _).symm
    exact h1.trans (bounded_integral_power_and_root _ (h_cell_property _ (by omega)))
  have h_recursive_extension : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (m : ℝ) + k + 4 ≤ Θ ^ 2 := by rw [← hrR]; linarith
    exact this.trans (bounded_integral_power_and_root 2 (h_cell_property _ (by omega)))
  have h_m_le_theta : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_m_le_n_3) r_le_theta
  have h_pos_mul : (5 * m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (by linarith : (5 * m : ℝ) + 4 ≤ Θ ^ 2).trans (bounded_integral_power_and_root 2 (h_cell_property _ (by omega)))
  have h_log_bound_96 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.2 ?_) zero_le_w_mul_d.2.1
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (by omega : i₀ ≤ g.K)
    exact mul_le_mul_of_nonneg_right this g.h_eta_pos_4.le
  have h_poly_ineq_6 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_4.le)
  have h_bound_122 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ analytic_approx (hle 2 (by omega))).trans zero_le_w_mul_d.2.2.1
  have h_final_2 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.beta_pos_x.le h_poly_ineq_6
  have iterated_tower_bounds_2 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right sc.sc_T_lower_bound valuation_subring_integral.le
  have h_open_condition : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith
  have h_beta_sc_bound : g.β * sc.T ≤ sc.G := (le_self_pow₀ h_product_ge_one hc0).trans hG
  have h_exp_le_2 : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_log_bound_96 g.beta_pos_x.le
  have h_varpi_le_sc : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith
  have r_ge_four : (R : ℝ) ≤ sc.G ^ 4 := valuation_compat.trans (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num))
  have h_witness_exists_2 : (3 : ℝ) ^ m * (m + 1) * q' * sc.T ^ 10 ≤ q := by
    refine le_trans ?_ approximation_bound_4
    have h3 : (3 : ℝ) ^ m ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) h_m_le_n_3
    have hm' : (m : ℝ) + 1 ≤ r + 1 := by
      have : (m : ℝ) ≤ r := by exact_mod_cast h_m_le_n_3
      linarith
    have hA : (3 : ℝ) ^ m * (m + 1) ≤ 3 ^ r * (r + 1) := mul_le_mul h3 hm' (by positivity) (by positivity)
    have hB : (0 : ℝ) ≤ q' * sc.T ^ 10 := mul_nonneg (by positivity) (pow_nonneg valuation_subring_integral.le _)
    calc (3 : ℝ) ^ m * (m + 1) * q' * sc.T ^ 10 = (3 ^ m * (m + 1)) * (q' * sc.T ^ 10) := by ring
      _ ≤ (3 ^ r * (r + 1)) * (q' * sc.T ^ 10) := mul_le_mul_of_nonneg_right hA hB
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
  have h_measure_bound_4 := hq w sc g (additive_combinatorics_sieve.main_hypothesis_bundle_main_sieve_estimate.mono (by omega) hR) (additive_combinatorics_sieve.power_and_inverse_bounds.downward_closing zero_le_w_mul_d (hle _ (by omega)))
    (h_pow_bound_21 int_to_rat_coe (hle _ (by omega))) h_omega_tends_zero (g_powers int_to_rat_coe (hle _ (by omega))) he Θ r m k hm1 main_conjunction_third_group_holds hrn r_le_theta hΘ (house_pow_le_pow_house int_to_rat_coe (hle _ (by omega))) h_sep hβ
    hη ϖ i₀ hi₀ h_archimedean_val hϖ f hf hft q q' N₁ R
    (le_trans (Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (by push_cast; rw [add_mul, one_mul]; linarith)) hN₁)
    (le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (by push_cast; rw [add_mul, one_mul]; linarith))
      (by positivity)) h_bound_6)
    approximation_bound_4 h_log_q_bound h_suppm_lt_q_prime trace_zero_x hR1 valuation_compat J convexity_majorization_property
  have h_sieve_bound_15 := h_approximation_9 w sc g (additive_combinatorics_sieve.main_hypothesis_bundle_main_sieve_estimate.mono (by omega) hR) (h_pow_bound_21 existence_result (hle _ (by omega))) h_omega_tends_zero (g_powers existence_result (hle _ (by omega))) Θ r
    m k hm1 main_conjunction_third_group_holds hrn r_le_theta hΘ (house_pow_le_pow_house existence_result (hle _ (by omega))) h_sep hβ hη ϖ i₀ h_archimedean_val hϖ f hf hft R hR1 r_ge_four q q' approximation_bound_4 h_log_two_nonneg h_suppm_lt_q_prime J
  have h_intro_var_28 := (main_smoothness_and_radius_result h_omega_tends_zero h_recursive_extension (spectral_character_approximation.three_branch_norm_bounds.step_function_bounded_three_branch_norm_bounds g f hf)
    (spectral_character_approximation.normalization_structure.weight_property_preservation.reindexed_value_bounded_by_one g f) J h_witness_exists_2 h_log_two_nonneg h_suppm_lt_q_prime (g_powers 100 (hle _ (by omega))) h_open_condition h_varpi_le_sc hR1 r_ge_four).1
  have h_log_n_bound : Real.log N₁ ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans h_mem_cast (le_trans (by linarith [Real.log_nonneg h_q_prime_pos]) h_log_two_nonneg)
  have cone_smul_separation := cone_smul_and_separation h_omega_tends_zero g (by omega : m ≤ sc.n) h_pos_mul i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ convexity_majorization_property trace_zero_x
    h_log_n_bound
  have h_kronecker : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := Real.rpow_nonneg valuation_subring_integral.le _
  have h_tail_sum_mono_2 : zmod_equidistribution_main.sieve_decay_power sc 5 ≤ zmod_equidistribution_main.sieve_decay_power sc 6 := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_frac_tail_bound : zmod_equidistribution_main.sieve_decay_power sc 6 ≤ Θ ^ (-((A : ℝ) + 10)) := by
    have h1 := negative_power_small (x := (1 / 3 : ℝ) ^ 6) h_cast_nonneg_4 h_scaled_bound_le_threshold (by norm_num)
    unfold zmod_equidistribution_main.sieve_decay_power
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound ?_)
    have : ((729 * (A + 10) : ℕ) : ℝ) ≤ c := by exact_mod_cast le_trans (Nat.mul_le_mul_right _ (by norm_num : 729 ≤ 1000)) (h_cell_property (A + 10) (by omega))
    push_cast at this
    norm_num
    linarith
  have hu : 0 < Θ ^ (-(A : ℝ)) := Real.rpow_pos_of_pos h_cast_nonneg_4 _
  have eval_sum_result : Θ ^ (-((A : ℝ) + 10)) ≤ Θ ^ (-(A : ℝ)) / 10000 := by
    rw [show -((A : ℝ) + 10) = -(A : ℝ) + (-10) by ring, Real.rpow_add h_cast_nonneg_4]
    have h_witness_57 : Θ ^ (-10 : ℝ) ≤ 1 / 10000 := by
      rw [Real.rpow_neg h_cast_nonneg_4.le]
      have h2 : (10000 : ℝ) ≤ Θ ^ (10 : ℝ) := by
        have h3 : Θ ^ (2 : ℝ) ≤ Θ ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (by norm_num)
        rw [Real.rpow_two, sq] at h3
        have h4 : (100 : ℝ) * 100 ≤ Θ * Θ := mul_le_mul hΘ hΘ (by norm_num) h_cast_nonneg_4.le
        linarith
      rw [one_div]
      exact inv_anti₀ (by norm_num) h2
    calc Θ ^ (-(A : ℝ)) * Θ ^ (-10 : ℝ) ≤ Θ ^ (-(A : ℝ)) * (1 / 10000) := mul_le_mul_of_nonneg_left h_witness_57 hu.le
      _ = Θ ^ (-(A : ℝ)) / 10000 := by ring
  have h1 : Θ ^ (-((A + 1 : ℕ) : ℝ)) ≤ Θ ^ (-(A : ℝ)) / 100 := by
    rw [show -((A + 1 : ℕ) : ℝ) = -(A : ℝ) + (-1) by push_cast; ring, Real.rpow_add h_cast_nonneg_4, Real.rpow_neg_one]
    have h_coeff_eq_5 : Θ⁻¹ ≤ 1 / 100 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hΘ
    calc Θ ^ (-(A : ℝ)) * Θ⁻¹ ≤ Θ ^ (-(A : ℝ)) * (1 / 100) := mul_le_mul_of_nonneg_left h_coeff_eq_5 hu.le
      _ = Θ ^ (-(A : ℝ)) / 100 := by ring
  have ho : 10 * zmod_equidistribution_main.sieve_decay_power sc 5 ≤ sc.T ^ (-(1 / 400 : ℝ)) := by
    have ten_le_theta_pow : (10 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := (by rw [pow_one]; linarith : (10 : ℝ) ≤ Θ ^ 1).trans (bounded_integral_power_and_root 1 (h_cell_property _ (by omega)))
    unfold zmod_equidistribution_main.sieve_decay_power
    calc 10 * sc.T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 5)) :=
          mul_le_mul_of_nonneg_right ten_le_theta_pow (Real.rpow_nonneg valuation_subring_integral.le _)
      _ = sc.T ^ (1 / 1000 + -((1 / 3 : ℝ) ^ 5)) := (Real.rpow_add valuation_subring_integral _ _).symm
      _ ≤ sc.T ^ (-(1 / 400 : ℝ)) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_bound_127 : 1 / sc.T ≤ 10 * zmod_equidistribution_main.sieve_decay_power sc 5 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    have h_coeff_eq_5 : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    rw [h_coeff_eq_5]
    have h2 : sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    linarith [Real.rpow_nonneg valuation_subring_integral.le (-((1 / 3 : ℝ) ^ 5))]
  have g_nonzero_tau : sc.τ ≠ 0 := sc.tau_positive_2.ne'
  have t_in_weight_le : sc.T / sc.τ ≤ g.β * sc.T := by
    have h_coeff_eq_5 : sc.T / sc.τ ≤ sc.T / g.β⁻¹ :=
      div_le_div_of_nonneg_left valuation_subring_integral.le (inv_pos.2 g.beta_pos_x) hR.1.2
    rw [div_inv_eq_mul] at h_coeff_eq_5
    linarith
  have beta_sc_le_exp : g.β * sc.T ≤ Real.exp Θ := by
    rw [← Real.exp_log (by linarith : 0 < g.β * sc.T)]
    exact Real.exp_le_exp.2 hβ
  have h_exp_bound_30 : Real.exp Θ ≤ Θ ^ (((int_to_rat_coe + 1 : ℕ) : ℝ) * Θ) := by
    rw [Real.rpow_def_of_pos h_cast_nonneg_4]
    apply Real.exp_le_exp.2
    have hl : 1 ≤ Real.log Θ := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hc1 : (1 : ℝ) ≤ ((int_to_rat_coe + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ int_to_rat_coe + 1)
    have hP : 1 ≤ Real.log Θ * ((int_to_rat_coe + 1 : ℕ) : ℝ) := one_le_mul_of_one_le_of_one_le hl hc1
    calc Θ = 1 * Θ := by ring
      _ ≤ (Real.log Θ * ((int_to_rat_coe + 1 : ℕ) : ℝ)) * Θ := mul_le_mul_of_nonneg_right hP h_cast_nonneg_4.le
      _ = Real.log Θ * (((int_to_rat_coe + 1 : ℕ) : ℝ) * Θ) := by ring
  have h_log_le_transfer : (N₁ : ℝ) ≤ sc.τ / sc.T * q' := by
    have reindexed_eq_t : 0 ≤ sc.τ / sc.T := div_nonneg sc.tau_positive_2.le valuation_subring_integral.le
    calc (N₁ : ℝ) = sc.τ / sc.T * (N₁ * (sc.T / sc.τ)) := by field_simp
      _ ≤ sc.τ / sc.T * (N₁ * Θ ^ (((int_to_rat_coe + 1 : ℕ) : ℝ) * Θ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (t_in_weight_le.trans (beta_sc_le_exp.trans h_exp_bound_30)) (by positivity)) reindexed_eq_t
      _ ≤ sc.τ / sc.T * q' := mul_le_mul_of_nonneg_left h_bound_6 reindexed_eq_t
  have ten_y_bound : 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * N₁ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ valuation_subring_integral]
    linarith
  have h_theta_integral : ((((5 * r - k : ℕ) : ℝ≥0)) : ℝ) ≤ Z := by
    rw [NNReal.coe_natCast]
    have h_coeff_eq_5 : ((5 * r - k : ℕ) : ℝ) ≤ 5 * r := by
      have : (5 * r - k : ℕ) ≤ 5 * r := Nat.sub_le _ _
      exact_mod_cast this
    have h_sq_le_cube_2 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
    linarith
  have card_eq_formula : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ Z := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    have h_sq_le_cube_2 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
    linarith
  refine ⟨q', N₁, h_decomp_bound, iN, construct_from_J m k J q' ϖ R, approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (convexity_majorization_property α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction),
    sc.τ / sc.T, Θ ^ (-((A + 1 : ℕ) : ℝ)), 20 * zmod_equidistribution_main.sieve_decay_power sc 6, 10 * zmod_equidistribution_main.sieve_decay_power sc 5, Z, ?_⟩
  have h_pow_bound : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := g_powers (10000 + 20 * ce) (hle _ h_lower_bound_47)
  refine ⟨z_lower_bound_2, hZT, h_sep.trans (theta_cubed_bound.trans h_last_result), h_pow_bound, div_pos sc.tau_positive_2 valuation_subring_integral, div_le_self sc.tau_positive_2.le analytic_approx,
    ten_y_bound, h_mem_cast.trans log_q_le_z, h_log_le_transfer, h_l_eq_q.trans log_q_le_z, h_theta_integral, card_eq_formula, h_measure_bound_4, ?_, ?_, ?_, h_sieve_bound_15, ?_, ?_, ?_⟩
  · exact ho
  · exact matrix_word_data.predicate_monotone_upper_predicate_height_bounds h_intro_var_28 (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)) (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)) le_rfl
  · exact matrix_word_data.predicate_monotone_upper_predicate_height_bounds cone_smul_separation.2 (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)) (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)) h_bound_127
  · exact monotone_in_threshold_cone_construction_equidistribution cone_smul_separation.1 (by linarith)
  · linarith
  · linarith

end spectral_character_approximation.normalization_structure.cone_construction_equidistribution
