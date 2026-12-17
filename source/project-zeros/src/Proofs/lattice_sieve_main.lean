module

public import Proofs.threshold_sieve_construction
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.geometric_grid_existence
public import Proofs.zeta_approximation_smoothness
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem power_root_inequality_lattice_sieve_indicator_bounds {Θ T : ℝ} {K j r : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ K ≤ T) (hr : r ≠ 0) (hj : j * r ≤ K) :
    Θ ^ j ≤ T ^ (1 / r : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  calc Θ ^ j = ((Θ ^ j) ^ r) ^ ((r : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by positivity) hr).symm
    _ ≤ (Θ ^ K) ^ ((r : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact pow_le_pow_right₀ hΘ hj) (by positivity)
    _ ≤ T ^ ((r : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hT (by positivity)
    _ = T ^ (1 / r : ℝ) := by rw [one_div]

theorem existence_large_prime {T η ε : ℝ} {kl uniform_zero_bound : ℕ} (hT : 100 ≤ T) (hη : 0 < η) (eta_bound : η ≤ 1 / 10)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (h_coeff_integrality : uniform_zero_bound = ⌈Real.log 2 / η⌉₊) (exists_compatible_beta : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    ∃ q₀ : ℕ, q₀.Prime ∧ (q₀ : ℝ) ≤ 10 / ε ∧ Real.exp (((kl + uniform_zero_bound : ℕ) : ℝ) * η) ≤ q₀ * (1 - 1 / T) := by
  have h_log_two_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have epsilon_minus_one_mem : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 (by linarith)
  have log_eta_identity : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg epsilon_minus_one_mem
  have h1 : (uniform_zero_bound : ℝ) * η < Real.log 2 + η := by
    have hc := Nat.ceil_lt_add_one (div_nonneg h_log_two_nonneg hη.le)
    rw [← h_coeff_integrality] at hc
    calc (uniform_zero_bound : ℝ) * η < (Real.log 2 / η + 1) * η := mul_lt_mul_of_pos_right hc hη
      _ = Real.log 2 + η := by field_simp
  have h2 : (kl : ℝ) * η < Real.log ε⁻¹ + η := by
    have hc := Nat.ceil_lt_add_one (div_nonneg log_eta_identity hη.le)
    rw [← exists_compatible_beta] at hc
    calc (kl : ℝ) * η < (Real.log ε⁻¹ / η + 1) * η := mul_lt_mul_of_pos_right hc hη
      _ = Real.log ε⁻¹ + η := by field_simp
  have hsum : ((kl + uniform_zero_bound : ℕ) : ℝ) * η < Real.log ε⁻¹ + Real.log 2 + 2 * η := by
    push_cast
    linarith
  have h_exp_bound_9 : Real.exp (2 * η) ≤ 1.24 := by
    have hx : |2 * η| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have h := Real.abs_exp_sub_one_sub_id_le hx
    rw [abs_le] at h
    nlinarith
  have hE : Real.exp (((kl + uniform_zero_bound : ℕ) : ℝ) * η) ≤ ε⁻¹ * 2 * 1.24 := by
    calc Real.exp (((kl + uniform_zero_bound : ℕ) : ℝ) * η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 2 + 2 * η) :=
          Real.exp_le_exp.2 hsum.le
      _ = ε⁻¹ * 2 * Real.exp (2 * η) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
      _ ≤ ε⁻¹ * 2 * 1.24 := by gcongr
  have hn₀ : ⌈3 / ε⌉₊ ≠ 0 := (Nat.ceil_pos.2 (by positivity)).ne'
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈3 / ε⌉₊ hn₀
  have hp3 : 3 / ε ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hlt.le)
  have h_eval_ne_zero : (p : ℝ) ≤ 10 / ε := by
    have hp2 : (p : ℝ) ≤ 2 * (⌈3 / ε⌉₊ : ℕ) := by exact_mod_cast hle
    have hc := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 3 / ε)
    have h_bound_86 : 40 ≤ 4 / ε := by
      rw [le_div_iff₀ hε]
      linarith
    have eval_sum_result : (10 : ℝ) / ε = 2 * (3 / ε) + 4 / ε := by ring
    linarith
  refine ⟨p, hp, h_eval_ne_zero, ?_⟩
  have hT' : (0.99 : ℝ) ≤ 1 - 1 / T := by
    have : 1 / T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have h_epsilon_eq_inv := inv_pos.2 hε
  calc Real.exp (((kl + uniform_zero_bound : ℕ) : ℝ) * η) ≤ ε⁻¹ * 2 * 1.24 := hE
    _ ≤ 3 / ε * 0.99 := by
        rw [div_eq_mul_inv]
        nlinarith
    _ ≤ p * (1 - 1 / T) := mul_le_mul hp3 hT' (by norm_num) (by positivity)

theorem monotone_decrease_of_c {c c' : ℕ} {sc : sieve_parameter_context} {g : Parameters} (hR : main_hypothesis_bundle_main_sieve_estimate c sc g) (hG : (g.β * sc.T) ^ c ≤ sc.G)
    (hc : c' ≤ c) : main_hypothesis_bundle_main_sieve_estimate c' sc g ∧ (g.β * sc.T) ^ c' ≤ sc.G := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  obtain ⟨⟨he, hτ⟩, hW⟩ := hR
  obtain ⟨-, -, h_beta_bound_12, -, -, -, -, -⟩ := id hW
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans h_beta_bound_12
  have beta_in_t : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  refine ⟨⟨⟨he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hc)), hτ⟩, integral_section_main.property_downward_in_c hW analytic_approx hc⟩,
    (pow_le_pow_right₀ beta_in_t hc).trans hG⟩

theorem existence_zeta_main (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ mod_Mprime_lift : ℕ, ∀ c : ℕ, mod_Mprime_lift ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters),
    main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (ε : ℝ) (i₀ kl uniform_zero_bound m : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → 10 / ε ≤ sc.T → kl ≤ i₀ → i₀ + uniform_zero_bound ≤ g.K →
      uniform_zero_bound = ⌈Real.log 2 / g.η⌉₊ → kl = ⌈Real.log ε⁻¹ / g.η⌉₊ → m ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], (10 / ε) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
    ∀ a : ℕ → ℝ → ℝ≥0, additive_combinatorics_sieve.decreasing_truncated_sequence_prop m a → g.consistent_weighting a → (∀ j μ, a j μ ≤ 1) →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound), μ ∈ g.pairing_map i) →
      ∃ ζ : structure_with_cell_distance_bound w sc q a, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
  obtain ⟨mod_Mprime_lift, hC⟩ := spectral_character_approximation.jacobian_chart_compatibility_lifting.main_theorem_zeta_smoothness hH
  refine ⟨mod_Mprime_lift, fun c hc w sc g hR hG ε i₀ kl uniform_zero_bound m hε hε' hη h_extra_24 h_ratio_ne_zero hK h_coeff_integrality exists_compatible_beta hm q _ hq hlq a ha imaginary_part_inequality h_main_implication_2 h_ball_bound_2 =>
    ?_⟩
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  obtain ⟨hR', hG'⟩ := monotone_decrease_of_c hR hG hc
  obtain ⟨q₀, hq₀, hq_prime, exp_nilpotent_intertiner⟩ := existence_large_prime sc.sc_T_lower_bound g.h_eta_pos_4 hη hε hε' h_coeff_integrality exists_compatible_beta
  have hLK : i₀ - kl + (kl + uniform_zero_bound) = i₀ + uniform_zero_bound := by omega
  refine hC w sc g hR' hG' q₀ hq₀ (hq_prime.trans h_extra_24) (i₀ - kl) (kl + uniform_zero_bound) (by omega) exp_nilpotent_intertiner a m hm ha h_main_implication_2 imaginary_part_inequality
    (by rw [hLK]; exact h_ball_bound_2) q ?_ hlq
  calc (q₀ : ℝ) ^ m * sc.T ^ mod_Mprime_lift ≤ (10 / ε) ^ m * sc.T ^ c :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hq_prime m) (pow_le_pow_right₀ analytic_approx hc) (by positivity)
          (by positivity)
    _ ≤ q := hq

theorem nonempty_existence (hH : additive_combinatorics_sieve.uniform_nonempty_property) (a : ℕ) : ∃ cF : ℕ, ∀ c : ℕ, cF ≤ c →
    ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), integral_section_main c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    sc.e = (sc.T ^ a)⁻¹ → g.β⁻¹ ≤ sc.τ → sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) →
    ∀ m : ℕ, m ≤ sc.n → ∀ b : ℕ → ℝ → ℝ≥0, additive_combinatorics_sieve.decreasing_truncated_sequence_prop m b → g.consistent_weighting b → (∀ j μ, b j μ ≤ 1) →
    ∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.field_sieve_data sc Q b) := by
  obtain ⟨cF, hF⟩ := spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.main_existence_theorem_geometric_grid_existence hH a
  refine ⟨cF, fun c hc w sc g hW hG he hτ height_product_bound_height_invariance_and_dependence m hm b hb h_main_implication_2 hb1 Q _ hq_bound h_log_bound_24 => ?_⟩
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  obtain ⟨-, -, h_beta_bound_12, -, -, -, -, -⟩ := id hW
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans h_beta_bound_12
  have beta_in_t : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have hW' : integral_section_main cF sc g sc.T := integral_section_main.property_downward_in_c hW analytic_approx hc
  have hG' : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ beta_in_t hc).trans hG
  obtain ⟨corollary_Q, h_bounded_height_3n, h_valuation, number_field_height_bound_main⟩ := id hb
  have decreasing_trunc_prop : additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n b := ⟨corollary_Q, h_bounded_height_3n, h_valuation, fun j hj => number_field_height_bound_main j (hm.trans hj)⟩
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.scaled_component_has P hP).2
  have valuation_bound_5 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q := by
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ beta_in_t hc) (pow_nonneg hY _)
      _ ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := height_product_bound_height_invariance_and_dependence
      _ ≤ Real.exp (Real.log Q) := Real.exp_le_exp.2 hq_bound
      _ = Q := Real.exp_log h_log_height_nonneg_2
  have h_log_eq : Real.log Q ≤ sc.T := by
    refine h_log_bound_24.trans ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  exact hF w sc g hW' hG' he hτ b Q decreasing_trunc_prop h_main_implication_2 hb1 valuation_bound_5 h_log_eq

def zeta_root_condition (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) (i₀ kl uniform_zero_bound m q : ℕ) [NeZero q] : Prop :=
  ∀ a : ℕ → ℝ → ℝ≥0, additive_combinatorics_sieve.decreasing_truncated_sequence_prop m a → g.consistent_weighting a → (∀ j μ, a j μ ≤ 1) →
    (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound), μ ∈ g.pairing_map i) →
    (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.field_sieve_data sc Q a)) ∧ ∃ ζ : structure_with_cell_distance_bound w sc q a, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ

theorem main_sieving_result (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c₀ sc g → integral_section_main c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    sc.e = (sc.T ^ ce)⁻¹ → zmod_equidistribution_main.sieve_condition sc →
    ∀ (Θ ε : ℝ) (i₀ kl uniform_zero_bound m : ℕ), 100 ≤ Θ → Θ ^ c ≤ sc.T → sc.n * Real.log sc.Y ≤ Θ → 0 < ε → ε ≤ 1 / 10 →
      ε⁻¹ ≤ Θ → g.η ≤ 1 / 10 → kl ≤ i₀ → i₀ + uniform_zero_bound ≤ g.K → uniform_zero_bound = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ → m ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], (10 / ε) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 → zeta_root_condition w sc g i₀ kl uniform_zero_bound m q := by
  obtain ⟨mod_Mprime_lift, hC⟩ := existence_zeta_main hH
  refine ⟨mod_Mprime_lift, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := nonempty_existence hH ce
  refine ⟨max (max mod_Mprime_lift cF) 4000, fun c hc w sc g hR hW hG he h_omega_tends_zero Θ ε i₀ kl uniform_zero_bound m hΘ h_scaled_bound_le_threshold h_sep hε hε' h_param_16 hη h_ratio_ne_zero hK
    h_coeff_integrality exists_compatible_beta hm q _ hq hlq => ?_⟩
  intro b hb h_main_implication_2 hb1 h_ball_bound_2
  have h_witness_62 : mod_Mprime_lift ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have h_c_sq_bound : 4000 ≤ c := le_trans (le_max_right _ _) hc
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  obtain ⟨-, -, h_beta_bound_12, hlo, -, -, -, -⟩ := id hW
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans h_beta_bound_12
  have beta_in_t : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
  have h_lo_bounded : sc.lo ≤ sc.Y := ((sc.scaled_component_has P hP).1).trans (sc.scaled_component_has P hP).2
  have h_r_bound_le_qy : 1 ≤ sc.Y := ((one_le_pow₀ beta_in_t).trans hlo).trans h_lo_bounded
  have log_height_nonneg : 0 < sc.Y := by linarith
  have hn1 : 1 ≤ sc.n := sc.n_at_least_one
  have mf_height_exponent_bound : Θ ^ 2 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h := power_root_inequality_lattice_sieve_indicator_bounds (j := 2) (r := 2000) (by linarith : (1 : ℝ) ≤ Θ) h_scaled_bound_le_threshold (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have h_strict_witness : sc.Y ^ sc.n ≤ Real.exp Θ := by
    calc sc.Y ^ sc.n = Real.exp (Real.log (sc.Y ^ sc.n)) := (Real.exp_log (pow_pos log_height_nonneg _)).symm
      _ = Real.exp (sc.n * Real.log sc.Y) := by rw [Real.log_pow]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 h_sep
  have height_product_bound_height_invariance_and_dependence : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := by
    have h1 : (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n := (hlo.trans h_lo_bounded).trans (le_self_pow₀ h_r_bound_le_qy (by omega))
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp Θ * Real.exp Θ :=
          mul_le_mul h_strict_witness (h1.trans h_strict_witness) (by positivity) (by positivity)
      _ = Real.exp (2 * Θ) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.exp_le_exp.2 (by nlinarith)
  have h_extra_24 : 10 / ε ≤ sc.T := by
    have h1 : 10 / ε ≤ 10 * Θ := by
      rw [div_eq_mul_inv]
      linarith
    have h2 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
        _ = sc.T := Real.rpow_one _
    nlinarith
  have galois_equivariance : (g.β * sc.T) ^ mod_Mprime_lift ≤ sc.G := (pow_le_pow_right₀ beta_in_t h_witness_62).trans hG
  have h_smooth_bound : (10 / ε) ^ m * sc.T ^ mod_Mprime_lift ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx h_witness_62) (by positivity)) hq
  exact ⟨hF c hcF w sc g hW hG he hR.1.2 height_product_bound_height_invariance_and_dependence m hm b hb h_main_implication_2 hb1,
    hC mod_Mprime_lift le_rfl w sc g hR galois_equivariance ε i₀ kl uniform_zero_bound m hε hε' hη h_extra_24 h_ratio_ne_zero hK h_coeff_integrality exists_compatible_beta hm q h_smooth_bound hlq b hb h_main_implication_2 hb1 h_ball_bound_2⟩

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds
