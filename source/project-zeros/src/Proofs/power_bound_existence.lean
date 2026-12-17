module
public import Proofs.weighted_sum_construction_3
public import Proofs.complexity_bound_proof
public import Proofs.additive_combinatorics_sieve_11
import Proofs.polynomial_approximation_existence
import Proofs.polynomial_approximation_core
import Proofs.step_function_partition_approximation
import Proofs.scaled_coefficient_degree
import Proofs.sieve_equidistribution_bound
import Proofs.approximation_transfer_2
import Proofs.monotone_approximability_radius
import Proofs.power_bound_estimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem power_inequality_root_bound_sieve_approximation {Θ T m : ℝ} {c k : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ c ≤ T) (hm : 0 < m) (hk : (k : ℝ) * m ≤ c) :
    Θ ^ k ≤ T ^ (1 / m) := by
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have h1 : Θ ^ ((k : ℝ) * m) ≤ T := by
    calc Θ ^ ((k : ℝ) * m) ≤ Θ ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hΘ hk
      _ = Θ ^ c := Real.rpow_natCast Θ c
      _ ≤ T := hT
  calc Θ ^ k = (Θ ^ ((k : ℝ) * m)) ^ (1 / m) := by
        rw [← Real.rpow_mul h_cast_nonneg_4, mul_assoc, mul_one_div_cancel hm.ne', mul_one, Real.rpow_natCast]
    _ ≤ T ^ (1 / m) := Real.rpow_le_rpow (Real.rpow_nonneg h_cast_nonneg_4 _) h1 (one_div_pos.mpr hm).le

theorem power_monotone_small_exponent {T : ℝ} (hT : 1 ≤ T) {j : ℕ} (hj : j ≤ 7) :
    T ^ (-((1 / 3 : ℝ) ^ j)) ≤ T ^ (-(1 / 2187 : ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le hT
  have h1 : (1 / 3 : ℝ) ^ 7 ≤ (1 / 3) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  have reduction_coordinate_height_dichotomy : (1 / 3 : ℝ) ^ 7 = 1 / 2187 := by norm_num
  rw [neg_le_neg_iff]
  linarith

theorem int_valuation (hTS : pairing_pattern_structure.main_complexity_bound_statement) (h_diff_implies_strict : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c₀ sc g →
    integral_section_main c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → zmod_equidistribution_main.sieve_condition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.pairing_map i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.field_sieve_data sc q (weighted_indicator_sum_sieve_approximation_2 g f)) (J' : ∀ l : Fin (r + 1), w.field_sieve_data sc q' (scaled_weighted_indicator_sum g f r l)),
      matrix_word_data.corner_distance_structure (construct_from_J r 0 J q' ϖ R)
        (approximation_data_field_sieve_construction.smul (10 * r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α : Unit × Fin (r + 1) => (J' α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (Θ ^ (-(A : ℝ))) := by
  obtain ⟨c₀, hc₀⟩ := galois_compositum_lift.existence_of_c0_for_polynomial_approximation hTS h_diff_implies_strict
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C, c₁, spectrum_map_comp, h_has_fderiv_2⟩ := hc₀ ce hce (A + 1)
  refine ⟨C, c₁ + 3000 * (A + 10), ?_⟩
  intro w sc g parameter_constraints_main h_extra_27 h_beta_in_g h_omega_tends_zero h_pow_le_17 he Θ r hr1 hrn r_le_theta hΘ h_scaled_bound_le_threshold h_sep h_valuation_bound_14 hη ϖ i₀ hi₀ h_archimedean_val hϖ f bilinear_form_neg_left hf R decomposition_x
    h_radius_bound_2 q q' _ _ h_eq_q hlq h_intro_42 J J'
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_sc_lower_bound
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_sc_lower_bound
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have h_cast_nonneg_4 : 0 < Θ := lt_of_lt_of_le (by norm_num) hΘ
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := analytic_approx.trans sc.t_upper_bound
  have hc1 : c₁ ≤ c₁ + 3000 * (A + 10) := by omega
  have iterated_tower_bounds_2 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine power_inequality_root_bound_sieve_approximation (m := 1000) h_defect_lower_bound h_scaled_bound_le_threshold (by norm_num) ?_
    have : ((2 * 1000 : ℕ) : ℝ) ≤ ((c₁ + 3000 * (A + 10) : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * 1000 ≤ c₁ + 3000 * (A + 10) by omega)
    push_cast at this ⊢
    linarith only [this]
  have mf_height_exponent_bound : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ h_cast_nonneg_4.le
  have hu : sc.T ^ (-(1 / 2187 : ℝ)) ≤ (Θ ^ A)⁻¹ * (Θ ^ 5)⁻¹ := by
    have h := power_inequality_root_bound_sieve_approximation (m := 2187) (k := A + 5) h_defect_lower_bound h_scaled_bound_le_threshold (by norm_num) (by
      have : (((A + 5) * 2187 : ℕ) : ℝ) ≤ ((c₁ + 3000 * (A + 10) : ℕ) : ℝ) := by
        exact_mod_cast (show (A + 5) * 2187 ≤ c₁ + 3000 * (A + 10) by omega)
      push_cast at this ⊢
      linarith only [this])
    rw [Real.rpow_neg valuation_subring_integral.le, ← mul_inv, ← pow_add]
    exact inv_anti₀ (pow_pos h_cast_nonneg_4 _) h
  have h_sum_bound_3 : ∀ j ≤ 7, zmod_equidistribution_main.sieve_decay_power sc j ≤ sc.T ^ (-(1 / 2187 : ℝ)) := fun j hj => power_monotone_small_exponent analytic_approx hj
  have hx0 : 0 ≤ (Θ ^ A)⁻¹ := inv_nonneg.2 (pow_nonneg h_cast_nonneg_4.le _)
  have hx1 : (Θ ^ A)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h_defect_lower_bound)
  have h5 : (Θ ^ 5)⁻¹ ≤ 1 / 10 ^ 10 := by
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
  have hu' : sc.T ^ (-(1 / 2187 : ℝ)) ≤ (Θ ^ A)⁻¹ / 10 ^ 10 := by
    calc _ ≤ (Θ ^ A)⁻¹ * (Θ ^ 5)⁻¹ := hu
      _ ≤ (Θ ^ A)⁻¹ * (1 / 10 ^ 10) := mul_le_mul_of_nonneg_left h5 hx0
      _ = (Θ ^ A)⁻¹ / 10 ^ 10 := by ring
  have hxA : Θ ^ (-(A : ℝ)) = (Θ ^ A)⁻¹ := by rw [Real.rpow_neg h_cast_nonneg_4.le, Real.rpow_natCast]
  have h_theta_inv_bound : Θ ^ (-((A + 1 : ℕ) : ℝ)) ≤ (Θ ^ A)⁻¹ / 100 := by
    rw [Real.rpow_neg h_cast_nonneg_4.le, Real.rpow_natCast, pow_succ, mul_inv]
    have : Θ⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hΘ
    calc (Θ ^ A)⁻¹ * Θ⁻¹ ≤ (Θ ^ A)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left this hx0
      _ = (Θ ^ A)⁻¹ / 100 := by ring
  have hW' := h_extra_27
  obtain ⟨_, exp_nilpotent_intertiner, h_bound_122, term_rcuemq, _, _, _, _⟩ := hW'
  have beta_ne_zero : 0 < g.β := g.beta_pos_x
  have hβ : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ analytic_approx (by omega)).trans h_bound_122
  have h_indep_family_2 : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_sc_lower_bound valuation_subring_integral.le
  have h_beta_bound_3 : g.β ≤ g.β * sc.T := le_mul_of_one_le_right beta_ne_zero.le analytic_approx
  have h_beta_times_t_ge_ten : 10 ≤ g.β * sc.T := by linarith only [h_beta_bound_3, hβ, h_indep_family_2, h_sc_lower_bound]
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := by linarith only [h_beta_times_t_ge_ten]
  have h_decay_bound_10 : g.β * sc.T ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := le_self_pow₀ h_product_ge_one (by omega)
  have h_lower_bound_2 : (7 : ℝ) ≤ sc.lo := by linarith only [term_rcuemq, h_decay_bound_10, h_beta_times_t_ge_ten]
  have h_dim_extension : i₀ ≤ g.K := by omega
  have h_poly_ineq_6 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_4.le)
  have h_log_bound_96 : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_dim_extension) g.h_eta_pos_4.le)) exp_nilpotent_intertiner
  have h_final_2 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right beta_ne_zero.le h_poly_ineq_6
  have h_exp_bound_24 : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_log_bound_96 beta_ne_zero.le
  have h_open_condition : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith only [h_final_2, hβ, h_indep_family_2, h_sc_lower_bound]
  have h_varpi_le_sc : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith only [h_exp_bound_24, h_decay_bound_10, h_beta_in_g, h_product_ge_one]
  have v_positive : (0 : ℝ) < ϖ := by linarith only [h_open_condition, valuation_subring_integral]
  have h_varpi_ne_zero : 0 < ϖ := by exact_mod_cast v_positive
  have theta_pow_bound : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := by
    rw [le_div_iff₀ v_positive, mul_comm]; exact decomposition_x
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_radius : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have h_log_pos_6 : 0 ≤ Real.log q := Real.log_nonneg integral_valued_implies_bounded_denominator
  have log_nonneg_11 : 0 ≤ Real.log q' := Real.log_nonneg h_radius
  have h_log_inverse_eq : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith only [hlq, log_nonneg_11]
  have h_log_bound_81 : Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith only [hlq, h_log_pos_6]
  have h_q_plus_one_bound : (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 ≤ (q : ℝ) := by
    calc (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ (q : ℝ) := h_eq_q
  have h_ineq_bound_3 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' := by
    have hC : (1 : ℝ) ≤ (C : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast spectrum_map_comp)
    have h2 : 10 * sc.T * g.β ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := by
      have : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := pow_le_pow_right₀ h_product_ge_one (by omega)
      have eval_sum_result : 10 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right h_beta_times_t_ge_ten (by linarith only [h_product_ge_one])
      linarith only [eval_sum_result, this]
    have h3 : 10 * sc.Y ^ sc.n * sc.T * g.β ≤ q' := by
      rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
      · have a1 := mul_le_mul_of_nonneg_left h2 hY
        have a2 : sc.Y ^ sc.n * (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) ≤
            (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (mul_nonneg hY (pow_nonneg (by linarith) _)) hC
        linarith only [a1, a2, h_intro_42]
      · linarith only [mul_neg_of_neg_of_pos hY (mul_pos valuation_subring_integral beta_ne_zero), h_radius]
    have h_beta : g.β ≠ 0 := beta_ne_zero.ne'
    calc 10 * sc.Y ^ sc.n * sc.T = g.β⁻¹ * (10 * sc.Y ^ sc.n * sc.T * g.β) := by
          rw [inv_mul_eq_div, mul_div_assoc, div_self h_beta, mul_one]
      _ ≤ g.β⁻¹ * q' := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 beta_ne_zero.le)
      _ ≤ sc.τ * q' := mul_le_mul_of_nonneg_right parameter_constraints_main.1.2 (by linarith only [h_radius])
  set main_theorem_chain_2_main_implication_chains := sc.T ^ (1 / 1000 : ℝ)
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ main_theorem_chain_2_main_implication_chains := by
    rw [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]; push_cast; linarith only [iterated_tower_bounds_2, mf_height_exponent_bound, hΘ, r_le_theta]
  have h_bound_51 : ((3 : ℕ) : ℝ) ≤ main_theorem_chain_2_main_implication_chains := by rw [Nat.cast_ofNat]; linarith only [iterated_tower_bounds_2, mf_height_exponent_bound, hΘ]
  have hc3 : ∀ i : Fin 3, (mk_renaming_perm (example_values i) : ℝ) + r + (optional_nnreal_val 0 (example_values i) : ℝ) ≤ main_theorem_chain_2_main_implication_chains := by
    intro i; fin_cases i <;> simp [example_values, mk_renaming_perm, optional_nnreal_val] <;> linarith only [iterated_tower_bounds_2, mf_height_exponent_bound, hΘ, r_le_theta]
  have boolean_component_weight : ∀ (i : Fin 3) (u : ℤ), example_values i = some u → |u| ≤ 2 := by
    intro i u h; fin_cases i <;> simp [example_values] at h <;> subst h <;> norm_num
  have existence_special_eigenvector : matrix_word_data.good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  have log_height_upper_bound_height_bounds_and_monotonicity : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith only [iterated_tower_bounds_2, mf_height_exponent_bound, hΘ]
    · simp <;> linarith only [iterated_tower_bounds_2, mf_height_exponent_bound, hΘ]
    · simp <;> linarith only [iterated_tower_bounds_2, mf_height_exponent_bound, hΘ]
  have g_pow_le_omega : sc.G ^ 100 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by omega)) h_pow_le_17
  have h_p_divides := fun i : Fin 3 => spectral_character_approximation.main_sieve_estimate.monotone_approximability_radius.bounded_coeff_monotone_increasing
    (sieve_equidistribution.secondary_sieve_bound (Q := fun _ : Unit × Fin (r + 1) => q) (Q' := fun _ : Unit × Fin (r + 1) => q')
      (g := fun _ => weighted_indicator_sum_sieve_approximation_2 g f) h_omega_tends_zero (example_values i) (boolean_component_weight i) (optional_nnreal_val 0 (example_values i)) (mk_renaming_perm (example_values i)) (hc3 i)
      (fun _ => J) (fun _ => h_ineq_bound_3) (fun _ => hlq) hcard) theta_pow_bound
  have main_chain_lower_bound : ((10 * r / 3 : ℝ≥0) : ℝ) ≤ main_theorem_chain_2_main_implication_chains := by push_cast; linarith only [iterated_tower_bounds_2, mf_height_exponent_bound, hΘ, r_le_theta]
  have h_eq_image : zmod_equidistribution_main.sieve_decay_power sc 5 ≤ 1 / 100 := by linarith only [h_sum_bound_3 5 (by norm_num), hu', hx1]
  have val_approximation := h_has_fderiv_2 w sc g parameter_constraints_main (additive_combinatorics_sieve.power_and_inverse_bounds.downward_closing h_extra_27 hc1)
    ((pow_le_pow_right₀ h_product_ge_one hc1).trans h_beta_in_g) h_omega_tends_zero ((pow_le_pow_right₀ wronskian_valuation_bounds_2 hc1).trans h_pow_le_17) he Θ r hr1 hrn r_le_theta hΘ
    ((pow_le_pow_right₀ h_defect_lower_bound hc1).trans h_scaled_bound_le_threshold) h_sep h_valuation_bound_14 hη ϖ i₀ hi₀ h_archimedean_val hϖ f bilinear_form_neg_left hf
  have box_extension_bound := sieve_equidistribution.approximation_to_limit (Φ := Unit) (r := r) h_omega_tends_zero fin3_embedding_injective (by norm_num) h_bound_51 existence_special_eigenvector log_height_upper_bound_height_bounds_and_monotonicity ϖ h_open_condition h_varpi_le_sc R
    h_radius_bound_2 g_pow_le_omega example_values boolean_component_weight (fun i => mk_renaming_perm (example_values i)) (fun i => optional_nnreal_val 0 (example_values i)) hc3
    (g := fun _ _ => weighted_indicator_sum_sieve_approximation_2 g f) (fun _ _ => J.iterative_join) (fun _ _ => J.le_one) hcard (Q := fun _ _ => q)
    (fun _ _ => h_log_inverse_eq) (fun _ _ => J) q' (fun _ _ => h_q_plus_one_bound) h_ineq_bound_3 h_eq_image h_p_divides (10 * r / 3 : ℝ≥0) main_chain_lower_bound
    (a' := fun α => scaled_weighted_indicator_sum g f r α.2) (fun α => (J' α.2).iterative_join) (fun α => (J' α.2).le_one) (fun α => J' α.2)
    (3⁻¹ * Θ ^ (-((A + 1 : ℕ) : ℝ))) (by
      refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω val_approximation (by linarith only [h_theta_inv_bound, hx1]) fun P hP h E hE => ?_
      have h7 : 7 ≤ (P : ℕ) := by
        have : (7 : ℝ) ≤ (P : ℕ) := h_lower_bound_2.trans (sc.scaled_component_has P hP).1
        exact_mod_cast this
      have hd := h E hE
      rw [galois_compositum_lift.main_bound_decomposition_polynomial_approximation_core g f bilinear_form_neg_left r 0 h_varpi_ne_zero P h7 hE, ← galois_compositum_lift.scaled_sum_equals_polynomial_sum (w := w) g f hr1 bilinear_form_neg_left P hE] at hd
      have e1 : ∀ z : (w.core P).W'.M.F, (10 * r : ℝ≥0) • z = (3 : ℝ≥0) • ((10 * r / 3 : ℝ≥0) • z) := by
        intro z; rw [smul_smul]; congr 1; exact NNReal.eq (by push_cast; ring)
      have norm_bound_7 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
      rw [e1, normed_smul_metric_space.dist_smul_nnreal, norm_bound_7] at hd
      refine le_of_mul_le_mul_left ?_ (by norm_num : (0 : ℝ) < 3)
      exact hd.trans (le_of_eq (by ring)))
  intro X hX
  have h1 := matrix_word_data.corner_distance_structure.smul 3 box_extension_bound X hX
  have e2 : ((approximation_data_field_sieve_construction.smul (10 * r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α : Unit × Fin (r + 1) => (J' α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X) =
      (approximation_data_field_sieve_construction.smul 3 (approximation_data_field_sieve_construction.smul (10 * r / 3 : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α : Unit × Fin (r + 1) => (J' α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))).Y X := by
    show (10 * r : ℝ≥0) • _ = (3 : ℝ≥0) • ((10 * r / 3 : ℝ≥0) • _)
    rw [smul_smul]; congr 1; exact NNReal.eq (by push_cast; ring)
  rw [e2]
  refine h1.trans ?_
  have norm_bound_7 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  rw [hxA, norm_bound_7]
  linarith only [h_theta_inv_bound, h_sum_bound_3 7 le_rfl, h_sum_bound_3 5 (by norm_num), hu', hx0]

theorem main_existence_variant_subset (hTS : pairing_pattern_structure.main_complexity_bound_statement) (h_diff_implies_strict : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c₀ sc g →
    integral_section_main c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → zmod_equidistribution_main.sieve_condition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ (U : Finset ℕ) (n' : ℕ), r ≤ n' → n' ≤ sc.n →
      (∀ i ∈ U, i < g.K ∧ g.pairing_map i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (∃ e' : ℕ, q' = 2 ^ e') → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.field_sieve_data sc q (weighted_indicator_sum_sieve_approximation_2 g fun i => if i ∈ U then n' else 0))
      (J' : ∀ l : Fin (r + 1), w.field_sieve_data sc q' (weighted_indicator_sum_sieve_approximation_3 g U r l)),
      matrix_word_data.corner_distance_structure (matrix_word_data.scale_tower (5 * r : ℝ≥0) (construct_from_J r 0 J q' ϖ R))
        (approximation_data_field_sieve_construction.smul (r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α : Unit × Fin (r + 1) => (J' α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
        (Θ ^ (-(A : ℝ))) :=
  galois_compositum_lift.main_theorem_polynomial_approximation_core hTS h_diff_implies_strict (int_valuation hTS h_diff_implies_strict)

end spectral_character_approximation.normalization_structure
