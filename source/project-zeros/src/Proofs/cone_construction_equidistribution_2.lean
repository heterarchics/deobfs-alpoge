module
public import Proofs.weighted_sum_construction_3
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.geometric_grid_existence
public import Proofs.sieve_weight_fiber_bounds
public import Proofs.cone_decomposition_equidistribution
public import Proofs.spectral_weight_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.cone_construction_equidistribution
open spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

namespace consistent_weighting_bounds

theorem g_map_well_defined (g : Parameters) {m : ℕ} (i₀ kl uniform_zero_bound : ℕ) (hK : i₀ + uniform_zero_bound ≤ g.K) (α : is_norm_on_R2 1 m) :
    g.consistent_weighting (pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · unfold pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems
    refine Finset.sum_congr rfl fun i' _ => ?_
    by_cases h : i' = i
    · subst h
      rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ']
      rfl
    · rw [Set.indicator_of_notMem (fun h' => h (spectral_character_approximation.normalization_structure.weight_property_preservation.g_fiber_injective h' hμ)),
        Set.indicator_of_notMem (fun h' => h (spectral_character_approximation.normalization_structure.weight_property_preservation.g_fiber_injective h' hμ'))]
  · unfold pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Set.indicator_of_notMem (hμ i (by have := (Finset.mem_Ico.1 hi).2; omega)), mul_zero]

theorem g_map_bounded_by_one (g : Parameters) {m : ℕ} (i₀ kl uniform_zero_bound : ℕ) (α : is_norm_on_R2 1 m) (j : ℕ) (μ : ℝ) :
    pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound α j μ ≤ 1 := by
  unfold pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems
  have hc : ∀ i, (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ 1 := by
    intro i
    split_ifs
    · rcases Nat.eq_zero_or_pos m with h0 | h0
      · simp [h0]
      · refine div_le_one_of_le₀ ?_ (by positivity)
        have h1 : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
        exact h1.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    · exact le_rfl
    · exact zero_le_one
  by_cases hex : ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound), μ ∈ g.pairing_map i
  · obtain ⟨i, hi, hμ⟩ := hex
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hμ, Pi.one_apply, mul_one]
      exact hc i
    · intro b _ hb
      rw [Set.indicator_of_notMem (fun h => hb (spectral_character_approximation.normalization_structure.weight_property_preservation.g_fiber_injective h hμ)), mul_zero]
    · intro h
      exact absurd hi h
  · push_neg at hex
    rw [Finset.sum_eq_zero fun i hi => by rw [Set.indicator_of_notMem (hex i hi), mul_zero]]
    exact zero_le_one

theorem power_le_exp_log (Y : ℝ) (n : ℕ) (hn : 1 ≤ n) : Y ^ n ≤ Real.exp (n * Real.log Y) := by
  rcases eq_or_ne Y 0 with h | h
  · subst h
    rw [zero_pow (by omega)]
    exact (Real.exp_pos _).le
  · calc Y ^ n ≤ |Y| ^ n := by rw [← abs_pow]; exact le_abs_self _
      _ = Real.exp (n * Real.log Y) := by
        rw [← Real.log_abs, ← Real.exp_log (pow_pos (abs_pos.2 h) n), Real.log_pow]

end consistent_weighting_bounds

set_option maxHeartbeats 800000 in
theorem exponential_product_inequalities (h_diff_implies_strict : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ c₀ : ℕ, ∀ ce D : ℕ, ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c₀ sc g →
    integral_section_main c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → zmod_equidistribution_main.sieve_condition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ kl : ℕ), kl ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.pairing_map i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∃ (q q' N₁ R : ℕ) (_ : NeZero q) (_ : NeZero q') (_ : NeZero N₁) (_ : w.field_sieve_data sc q (weighted_indicator_sum_sieve_approximation_2 g f))
      (_ : ∀ α : Unit × Fin (m + 1), w.field_sieve_data sc N₁ (pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), α.2))),
      Θ ^ ((D : ℝ) * Θ) ≤ N₁ ∧ (N₁ : ℝ) * Θ ^ ((D : ℝ) * Θ) ≤ q' ∧ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q ∧
      Real.log q ≤ (D + c₂) * Θ ^ 3 ∧ 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' ∧ 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * N₁ ∧
      (ϖ : ℝ) * sc.G ^ 2 ≤ R ∧ (R : ℝ) ≤ sc.G ^ 3 := by
  refine ⟨0, fun ce D => ?_⟩
  obtain ⟨cF, hF⟩ := spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.main_existence_theorem_geometric_grid_existence h_diff_implies_strict ce
  refine ⟨cF + D + 22, fun c hc => ?_⟩
  intro w sc g parameter_constraints_main hW hG h_omega_tends_zero _ he Θ r m k hm main_conjunction_third_group_holds hrn r_le_theta hΘ h_scaled_bound_le_threshold h_sep beta_in_t _ ϖ i₀ kl _ hK hϖ f bilinear_form_neg_left hft
  have c1_nonneg : (10 : ℝ) ≤ c := by exact_mod_cast (show 10 ≤ c by omega)
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_omega_tends_zero.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have beta_ne_zero := g.beta_pos_x
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx) hW.2.2.1
  have hB1 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have hB0 : 0 < g.β * sc.T := by linarith
  have h_log_abs_norm : Real.log sc.T ≤ Θ := by
    have := Real.log_le_log valuation_subring_integral (le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta)
    linarith
  have hτ : g.β⁻¹ ≤ sc.τ := parameter_constraints_main.1.2
  have g_nonzero_tau : 0 < sc.τ := lt_of_lt_of_le (inv_pos.2 beta_ne_zero) hτ
  have h_tau_fixed_2 : sc.τ⁻¹ ≤ g.β := (inv_le_comm₀ g_nonzero_tau beta_ne_zero).2 hτ
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have h_log_le_theta_3 : Real.log Θ ≤ Θ := (Real.log_le_sub_one_of_pos h_cast_nonneg_4).trans (by linarith)
  have theta_le_theta_sq : Θ ≤ Θ ^ 2 := by nlinarith
  have theta_cubed_bound : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have := mul_le_mul_of_nonneg_left hΘ (sq_nonneg Θ)
    linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have cf_log_nonneg : (0 : ℝ) ≤ cF := Nat.cast_nonneg cF
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have eB : g.β * sc.T ≤ Real.exp Θ := by
    rw [← Real.exp_log hB0]
    exact Real.exp_le_exp.2 beta_in_t
  have eT : sc.T ≤ Real.exp Θ := by
    rw [← Real.exp_log valuation_subring_integral]
    exact Real.exp_le_exp.2 h_log_abs_norm
  have teichmuller_lift_one_teichmuller_lift_aggregation : sc.Y ^ sc.n ≤ Real.exp Θ :=
    (consistent_weighting_bounds.power_le_exp_log _ _ sc.n_at_least_one).trans (Real.exp_le_exp.2 h_sep)
  have h_one_le_rpow : 1 ≤ Θ ^ ((D : ℝ) * Θ) := Real.one_le_rpow h_defect_lower_bound (mul_nonneg hD0 h_cast_nonneg_4.le)
  have h_threshold_bound_6 : (D : ℝ) * Θ ^ 2 ≤ ((D : ℝ) + cF + 2) * Θ ^ 2 := by nlinarith [sq_nonneg Θ]
  have nonvanishing_product_lambda_action_and_filtration : Θ ^ ((D : ℝ) * Θ) ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := by
    rw [Real.rpow_def_of_pos h_cast_nonneg_4]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left h_log_le_theta_3 (mul_nonneg hD0 h_cast_nonneg_4.le)
    linarith
  have h_exp_bound_28 : (g.β * sc.T) ^ cF ≤ Real.exp (cF * Θ) := by
    calc (g.β * sc.T) ^ cF ≤ Real.exp Θ ^ cF := pow_le_pow_left₀ hB0.le eB cF
      _ = Real.exp (cF * Θ) := (Real.exp_nat_mul Θ cF).symm
  have eA : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := by
    have h1 := mul_le_mul teichmuller_lift_one_teichmuller_lift_aggregation h_exp_bound_28 (pow_nonneg hB0.le _) (Real.exp_pos _).le
    rw [← Real.exp_add] at h1
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_left theta_le_theta_sq cf_log_nonneg
    nlinarith
  have eZ : 10 * sc.Y ^ sc.n * sc.T / sc.τ ≤ 10 * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := by
    have h1 : 10 * sc.Y ^ sc.n * sc.T ≤ 10 * Real.exp Θ * sc.T :=
      mul_le_mul_of_nonneg_right (by linarith) valuation_subring_integral.le
    have h2 : 10 * sc.Y ^ sc.n * sc.T / sc.τ ≤ 10 * Real.exp Θ * sc.T / sc.τ := div_le_div_of_nonneg_right h1 g_nonzero_tau.le
    have h3 : 10 * Real.exp Θ * sc.T / sc.τ ≤ 10 * Real.exp Θ * (sc.T * g.β) := by
      rw [div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_tau_fixed_2 valuation_subring_integral.le) (by positivity)
    have h4 : sc.T * g.β ≤ Real.exp Θ := by linarith
    have h5 : Real.exp Θ * Real.exp Θ ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg Θ])
    linarith [mul_le_mul_of_nonneg_left h4 (Real.exp_pos Θ).le]
  have fourier_parity : 1 ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := Real.one_le_exp (by positivity)
  have h_idempotent : 1 ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) := one_le_mul_of_one_le_of_one_le fourier_parity fourier_parity
  have hM1 : 1 ≤ max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) := le_trans h_one_le_rpow (le_trans (le_max_left _ _) (le_max_left _ _))
  have m_upper_bound : max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) ≤ 10 * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) :=
    max_le (max_le (by linarith [Real.exp_pos (((D : ℝ) + cF + 2) * Θ ^ 2)]) (by linarith [Real.exp_pos (((D : ℝ) + cF + 2) * Θ ^ 2)])) eZ
  set N₁ : ℕ := ⌈max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ)⌉₊ with hN₁
  have hMN : max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) ≤ N₁ := Nat.le_ceil _
  have hN1 : (1 : ℝ) ≤ N₁ := le_trans hM1 hMN
  have h_n1_upper_bound : (N₁ : ℝ) ≤ 2 * max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ) by linarith)
    linarith
  set q' : ℕ := ⌈(N₁ : ℝ) * Θ ^ ((D : ℝ) * Θ)⌉₊ with hq'
  have n_theta_pow_le_q : (N₁ : ℝ) * Θ ^ ((D : ℝ) * Θ) ≤ q' := Nat.le_ceil _
  have h_n1_le_mul : (N₁ : ℝ) ≤ N₁ * Θ ^ ((D : ℝ) * Θ) := le_mul_of_one_le_right (by linarith) h_one_le_rpow
  have q_upper_bound : (q' : ℝ) ≤ 40 * (Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2)) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ N₁ * Θ ^ ((D : ℝ) * Θ) by linarith)
    have h2 := mul_le_mul (show (N₁ : ℝ) ≤ 20 * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) by linarith) nonvanishing_product_lambda_action_and_filtration (by linarith) (by positivity)
    linarith
  set q : ℕ := ⌈(q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10⌉₊ with hq
  have approximation_bound_4 : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q := Nat.le_ceil _
  have one_le_mul_2 : (q' : ℝ) ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by
    have h1 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
    have h3 : (1 : ℝ) ≤ 3 ^ r * (r + 1) := one_le_mul_of_one_le_of_one_le h1 (by linarith)
    have h4 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le h3 h2
    have := le_mul_of_one_le_right (Nat.cast_nonneg q' : (0 : ℝ) ≤ q') h4
    linarith
  have h_q_upper_bound : (q : ℝ) ≤ 2 * ((q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 by linarith)
    linarith
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by linarith
  have h_a_le_bound : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q := by linarith [le_trans (le_max_right _ _) (le_max_left _ _ : _ ≤ max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ))]
  have h_log_le_transfer : (N₁ : ℝ) ≤ q := by linarith
  have h_prop_factorization : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have f1 : (3 : ℝ) ^ r ≤ Real.exp 2 ^ r := pow_le_pow_left₀ (by norm_num) h_prop_factorization r
  have f2 : (r : ℝ) + 1 ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
  have swap_first_second_components : sc.T ^ 10 ≤ Real.exp Θ ^ 10 := pow_le_pow_left₀ valuation_subring_integral.le eT 10
  have m1 := mul_le_mul q_upper_bound f1 (by positivity) (by positivity)
  have double_poly_map := mul_le_mul m1 f2 (by positivity) (by positivity)
  have implication_chain_3 := mul_le_mul double_poly_map swap_first_second_components (by positivity) (by positivity)
  have hXe : Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp 2 ^ r * Real.exp r * Real.exp Θ ^ 10 = Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2 + ((D : ℝ) + cF + 2) * Θ ^ 2 + (r : ℝ) * 2 + r + ((10 : ℕ) : ℝ) * Θ) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
  have h80 : (80 : ℝ) ≤ Real.exp 7 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 := pow_le_pow_left₀ (by norm_num) h1 7
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2
    linarith
  have h_approx_3 : (q : ℝ) ≤ Real.exp (7 + (((D : ℝ) + cF + 2) * Θ ^ 2 + ((D : ℝ) + cF + 2) * Θ ^ 2 + (r : ℝ) * 2 + r + ((10 : ℕ) : ℝ) * Θ)) := by
    rw [Real.exp_add, ← hXe]
    have := mul_le_mul_of_nonneg_right h80 (show 0 ≤ Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp (((D : ℝ) + cF + 2) * Θ ^ 2) * Real.exp 2 ^ r * Real.exp r * Real.exp Θ ^ 10 by positivity)
    linarith
  have h_log_inverse_eq : Real.log q ≤ 7 + (((D : ℝ) + cF + 2) * Θ ^ 2 + ((D : ℝ) + cF + 2) * Θ ^ 2 + (r : ℝ) * 2 + r + ((10 : ℕ) : ℝ) * Θ) := by
    have := Real.log_le_log (by linarith) h_approx_3
    rwa [Real.log_exp] at this
  push_cast at h_log_inverse_eq
  have log_q_upper_bound : Real.log q ≤ ((D : ℝ) + (cF + D + 22 : ℕ)) * Θ ^ 3 := by
    push_cast
    have a1 := mul_le_mul_of_nonneg_left theta_cubed_bound hD0
    have a2 := mul_le_mul_of_nonneg_left theta_cubed_bound cf_log_nonneg
    have a3 := mul_nonneg hD0 (sq_nonneg Θ)
    have a_le_t_minus_invR_times_J_with_Q := mul_nonneg cf_log_nonneg (sq_nonneg Θ)
    linarith
  have house_pow_le_pow_house : (2 * c : ℝ) * Θ ^ 3 ≤ Θ ^ c := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) (c - 3)
    have hcast : ((c - 3 : ℕ) : ℝ) = (c : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hcast, show 1 + (Θ - 1) = Θ by ring] at hb
    have h_iterate_bound_9 := mul_le_mul_of_nonneg_left (show (99 : ℝ) ≤ Θ - 1 by linarith) (show (0 : ℝ) ≤ (c : ℝ) - 3 by linarith)
    have h_bound_78 : (2 * c : ℝ) ≤ Θ ^ (c - 3) := by linarith
    calc (2 * c : ℝ) * Θ ^ 3 ≤ Θ ^ (c - 3) * Θ ^ 3 := mul_le_mul_of_nonneg_right h_bound_78 (pow_nonneg h_cast_nonneg_4.le 3)
      _ = Θ ^ c := by rw [← pow_add]; congr 1; omega
  have log_q_le_sc_2 : Real.log q ≤ sc.T := by
    have h1 : ((D : ℝ) + (cF + D + 22 : ℕ)) ≤ 2 * c := by
      have : D + (cF + D + 22) ≤ 2 * c := by omega
      exact_mod_cast this
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg h_cast_nonneg_4.le 3)
    linarith
  have log_bound_26 : Real.log N₁ ≤ sc.T := le_trans (Real.log_le_log (by linarith) h_log_le_transfer) log_q_le_sc_2
  have zero_character_bounded_denominator : q ≠ 0 := (Nat.cast_pos.1 (by linarith : (0 : ℝ) < q)).ne'
  have q_ne_zero_6 : q' ≠ 0 := (Nat.cast_pos.1 (by linarith : (0 : ℝ) < q')).ne'
  have valuation_bound_submodule_2 : N₁ ≠ 0 := (Nat.cast_pos.1 (by linarith : (0 : ℝ) < N₁)).ne'
  haveI : NeZero q := ⟨zero_character_bounded_denominator⟩
  haveI : NeZero N₁ := ⟨valuation_bound_submodule_2⟩
  have h_w_le_truncation : integral_section_main cF sc g sc.T := spectral_character_approximation.normalization_structure.galois_compositum_lift.sieve_weight_fiber_structure.downward_closing (by omega) hW
  have h_option_equiv_eq : (g.β * sc.T) ^ cF ≤ sc.G := le_trans (pow_le_pow_right₀ hB1 (by omega)) hG
  obtain ⟨J₁⟩ := hF w sc g h_w_le_truncation h_option_equiv_eq he hτ (weighted_indicator_sum_sieve_approximation_2 g f) q (spectral_character_approximation.three_branch_norm_bounds.step_function_bounded_three_branch_norm_bounds g f bilinear_form_neg_left)
    (spectral_character_approximation.normalization_structure.weight_property_preservation.reindexing_preserves_property g f) (spectral_character_approximation.normalization_structure.weight_property_preservation.reindexed_value_bounded_by_one g f) h_a_le_bound log_q_le_sc_2
  have h_compat_4 : ∀ α : Unit × Fin (m + 1),
      Nonempty (w.field_sieve_data sc N₁ (pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), α.2))) := fun α =>
    hF w sc g h_w_le_truncation h_option_equiv_eq he hτ _ N₁ (cone_bound_from_g g (by omega) i₀ kl _ _) (consistent_weighting_bounds.g_map_well_defined g i₀ kl _ hK _)
      (consistent_weighting_bounds.g_map_bounded_by_one g i₀ kl _ _) (by linarith [le_trans (le_max_right _ _) (le_max_left _ _ : _ ≤ max (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ))])
      log_bound_26
  have exp_nilpotent_intertiner : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ g.h_eta_pos_4.le)) hW.2.1
    exact_mod_cast (show i₀ ≤ g.K by omega)
  have h_bound_ge : g.β * sc.T ≤ sc.G := by
    have := pow_le_pow_right₀ hB1 (show 1 ≤ c by omega)
    rw [pow_one] at this
    linarith
  have h_varpi_le_sc : (ϖ : ℝ) ≤ 2 / 5 * sc.G := by
    rw [hϖ]
    have := mul_le_mul_of_nonneg_left exp_nilpotent_intertiner beta_ne_zero.le
    linarith
  have term_pfijol : 2 ≤ sc.G := by
    have eval_sum_result : (10 : ℝ) ^ 1 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [pow_one] at eval_sum_result
    have t_plus_s1_ne : (10 : ℝ) ≤ sc.T := le_trans eval_sum_result h_omega_tends_zero.1
    have := le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
    linarith
  have field_descent_to_valuation : sc.G ≤ sc.G ^ 3 := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ sc.G by linarith) (show 1 ≤ 3 by norm_num)
    rwa [pow_one] at this
  have varpi_g_sq_bound : (ϖ : ℝ) * sc.G ^ 2 ≤ 2 / 5 * sc.G ^ 3 := by
    have := mul_le_mul_of_nonneg_right h_varpi_le_sc (sq_nonneg sc.G)
    linarith
  have hR := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ϖ * sc.G ^ 2 by positivity)
  refine ⟨q, q', N₁, ⌈(ϖ : ℝ) * sc.G ^ 2⌉₊, ⟨zero_character_bounded_denominator⟩, ⟨q_ne_zero_6⟩, ⟨valuation_bound_submodule_2⟩, J₁, fun α => (h_compat_4 α).some,
    by linarith [le_trans (le_max_left _ _) (le_max_left (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ))], n_theta_pow_le_q, approximation_bound_4, log_q_upper_bound, ?_, ?_, Nat.le_ceil _, by linarith⟩
  · have h_quadratic_eq : 10 * sc.Y ^ sc.n * sc.T / sc.τ ≤ q' := by linarith [le_max_right (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ)]
    rw [div_le_iff₀ g_nonzero_tau] at h_quadratic_eq
    linarith
  · have threshold_bound_4 : 10 * sc.Y ^ sc.n * sc.T / sc.τ ≤ N₁ := by linarith [le_max_right (max (Θ ^ ((D : ℝ) * Θ)) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) (10 * sc.Y ^ sc.n * sc.T / sc.τ)]
    rw [div_le_iff₀ g_nonzero_tau] at threshold_bound_4
    linarith

end spectral_character_approximation.normalization_structure.cone_construction_equidistribution
