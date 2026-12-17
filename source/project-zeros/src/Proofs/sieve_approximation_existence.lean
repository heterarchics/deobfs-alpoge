module
public import Proofs.residue_sieve_approximation
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.lattice_sieve_bounds
public import Proofs.zmod_encoding_bounds
public import Proofs.threshold_cardinality_bound
public import Proofs.lattice_sieve_bounds_2
public import Proofs.lattice_sieve_main

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

def main_approximation_existence_sieve_approximation_main_theorems : Prop :=
  ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C c : ℕ, 8 ≤ C ∧ 2 ≤ c ∧ ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c₀ sc g →
    integral_section_main c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → zmod_equidistribution_main.sieve_condition sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ), kl ≤ i₀ → i₀ + uniform_zero_bound ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → uniform_zero_bound = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∃ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (lifted_eval 𝓔 N) ∧
      (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        matrix_word_data.corner_distance_structure (filter_construction_sieve_constructions_2 (w := w) 𝓔 N ϖ R) (matrix_word_data.perturbed_element_construction (5 * m : ℝ≥0) id (filter_refinement 𝓔 N ϖ R)) (zmod_equidistribution_main.sieve_decay_power sc 6) ∧
        matrix_word_data.valuation_ordering_property (filter_refinement (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (zmod_equidistribution_main.sieve_decay_power sc 7) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc N₁ (weighted_sum_indicator_sieve_approximation_main_theorems g i₀ kl uniform_zero_bound α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
            Le (shift_modular (𝓔 := 𝓔) (N₁ := N₁)) (filter_refinement (w := w) 𝓔 N ϖ R)
              (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction))
              (C * m ^ 3 * √(ε * κ) + zmod_equidistribution_main.sieve_decay_power sc 7))

set_option maxHeartbeats 800000 in
theorem main_existence_from_hypotheses_sieve_approximation_main_theorems (hF : main_existence_statement_sieve_constructions) (hH : additive_combinatorics_sieve.uniform_nonempty_property) : main_approximation_existence_sieve_approximation_main_theorems := by
  obtain ⟨complex_valued_function, cF, hFs⟩ := hF
  obtain ⟨matrix_growth_condition_closure, mixed_convex_flow, infimum_related_value⟩ := lattice_sieve_indicator_bounds.main_threshold_theorem
  obtain ⟨consistency_on_inl, nat_matrix_to_real, hrank⟩ := lattice_sieve_indicator_bounds.theorem_main_lattice_sieve_bound
  obtain ⟨hilbert_irreducibility_condition, int_to_complex_embedding_multivariate_system_framework, sieve_indicator_bound⟩ := lattice_sieve_indicator_bounds.main_existence_result_lattice_sieve_indicator_bounds
  obtain ⟨cN, hmono⟩ := lattice_sieve_indicator_bounds.main_approximation_bound_lattice_sieve_indicator_bounds
  obtain ⟨cs_property, sieving_result⟩ := lattice_sieve_indicator_bounds.main_sieving_result hH
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = complex_valued_function + (consistency_on_inl + hilbert_irreducibility_condition) * (complex_valued_function + 2) + 211 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 2 * A + 210 + matrix_growth_condition_closure + consistency_on_inl + hilbert_irreducibility_condition + complex_valued_function + 10 := ⟨_, rfl⟩
  obtain ⟨cr, h_basis_ext⟩ : ∃ cr : ℕ, cr = nat_matrix_to_real + 10 := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, K₀ = 1000 * C + cr + cF + mixed_convex_flow + int_to_complex_embedding_multivariate_system_framework + cN + 20100 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * K₀ + 2 * cN + 40 + cs_property := ⟨_, rfl⟩
  refine ⟨K, fun ce hce => ?_⟩
  obtain ⟨c₂, hsup⟩ := sieving_result ce (by omega)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = K + c₂ := ⟨_, rfl⟩
  refine ⟨C, c, by omega, by omega, ?_⟩
  intro w sc g r_nonneg zero_le_w_mul_d hG h_pow_le_17 he hT ε Θ m κ hε epsilon_minus_one_mem hη hκ hm hmn h_m_le_theta kappa_le_theta h_param_16 hY hΘ h_c_le_theta h_scaled_bound_le_threshold ϖ i₀ kl uniform_zero_bound exists_compatible_beta h_coeff_integrality hϖ
    val_lt_log kl_lower_bound N _ hN log_bound_26
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have parameter_constraints_main : ∀ j, j ≤ K → main_hypothesis_bundle_main_sieve_estimate j sc g := fun j hj => additive_combinatorics_sieve.main_hypothesis_bundle_main_sieve_estimate.mono hj r_nonneg
  have defect_pow_le : ∀ j, j ≤ c → Θ ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ h_defect_lower_bound hj).trans h_scaled_bound_le_threshold
  have one_le_exp_beta : (1 : ℝ) ≤ g.β * sc.T := by
    have h1 : sc.T ^ c ≤ g.β := zero_le_w_mul_d.2.2.1
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ analytic_approx
    exact one_le_mul_of_one_le_of_one_le (h2.trans h1) analytic_approx
  have h_eval_split : ∀ j, j ≤ c → (g.β * sc.T) ^ j ≤ sc.G := fun j hj => (pow_le_pow_right₀ one_le_exp_beta hj).trans hG
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := le_trans analytic_approx sc.t_upper_bound
  have h_pow_le_9 : ∀ j, j ≤ c → sc.G ^ j ≤ sc.ω.Λ := fun j hj => (pow_le_pow_right₀ wronskian_valuation_bounds_2 hj).trans h_pow_le_17
  have intro_hypothesis_4 : ∀ D : ℕ, D ≤ C → (D : ℝ) ≤ Θ := fun D hD => le_trans (by exact_mod_cast hD) h_c_le_theta
  have theta_power_bound_2 : Θ ^ (1000 * C) ≤ sc.T := defect_pow_le _ (by omega)
  have theta_pow_four_pos : 4 * Θ ≤ sc.T := by
    have h2 := defect_pow_le 2 (by omega)
    nlinarith only [h2, hΘ]
  have eval_mod_p_zero : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h := lattice_sieve_indicator_bounds.power_bound_from_exponent (j := 1) (r := 2000) h_defect_lower_bound h_scaled_bound_le_threshold (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have sieve_card_bound := lattice_sieve_indicator_bounds.log_power_inequality_lattice_sieve_indicator_bounds hΘ h_scaled_bound_le_threshold (by omega)
  have h_r_bound_le_qy : Real.log sc.Y ≤ Θ := by
    rcases le_or_gt (Real.log sc.Y) 0 with h | h
    · linarith
    · have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
      nlinarith only [hn, h, hY]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_epsilon_eq_inv : (10 : ℝ) ≤ ε⁻¹ := by
    have h := one_div_le_one_div_of_le hε epsilon_minus_one_mem
    norm_num at h
    linarith
  have pow_sq_le_kappa : ε⁻¹ ^ 2 ≤ (κ : ℝ) := hκ ▸ Nat.le_ceil _
  have h_kappa_ge_one : (1 : ℝ) ≤ κ := le_trans (one_le_pow₀ (by linarith)) pow_sq_le_kappa
  have h_one_le_eps_kappa : 1 ≤ ε * (κ : ℝ) := by
    have h1 : ε * ε⁻¹ ^ 2 = ε⁻¹ := by field_simp
    nlinarith only [mul_le_mul_of_nonneg_left pow_sq_le_kappa hε.le, h1, h_epsilon_eq_inv]
  have hs1 : (1 : ℝ) ≤ √(ε * κ) := Real.one_le_sqrt.mpr h_one_le_eps_kappa
  have spectrum_map_comp : (1 : ℝ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have h_card_le_m : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le h_kappa_ge_one hm1
  have h_one_le_kappa_m : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ h_card_le_m
  have p_eq_maximal_ideal : (1 : ℝ) ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ spectrum_map_comp) h_one_le_kappa_m
  have c_plus_eps_pos : (1 : ℝ) ≤ (C : ℝ) / ε := by rw [le_div_iff₀ hε]; linarith only [spectrum_map_comp, epsilon_minus_one_mem]
  have kappa_m1_bound : ((κ * (m + 1) : ℕ) : ℝ) ≤ Θ ^ 3 := by
    have h1 : (m : ℝ) + 1 ≤ Θ * Θ := by nlinarith only [h_m_le_theta, hΘ]
    have h2 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (Θ * Θ) := mul_le_mul kappa_le_theta h1 (by positivity) (by positivity)
    calc ((κ * (m + 1) : ℕ) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by push_cast; ring
      _ ≤ Θ * (Θ * Θ) := h2
      _ = Θ ^ 3 := by ring
  have hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine kappa_m1_bound.trans ?_
    have h := lattice_sieve_indicator_bounds.power_bound_from_exponent (j := 3) (r := 1000) h_defect_lower_bound h_scaled_bound_le_threshold (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have h_degree_le_n : sc.T ^ c ≤ N := by
    refine le_trans ?_ hN
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) := one_le_pow₀ c_plus_eps_pos
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h1 h_one_le_kappa_m)
  have hNF : ∀ D : ℕ, D ≤ C → ∀ j r, j ≤ c → r ≤ m → ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ N := by
    intro D hD j r hj hr
    calc ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
          refine mul_le_mul ?_ (pow_le_pow_right₀ analytic_approx hj) (by positivity) (by positivity)
          calc ((D : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r := by gcongr <;> exact_mod_cast hD
            _ ≤ ((C : ℝ) / ε) ^ (2 * m) := pow_le_pow_right₀ c_plus_eps_pos (by omega)
            _ ≤ _ := le_mul_of_one_le_right (by positivity) h_one_le_kappa_m
      _ ≤ N := hN
  obtain ⟨𝓔, h_empty, hinj, log_height_upper_bound_height_bounds_and_monotonicity, cubic_diophantine_bound_for_helper_fn⟩ := hFs w sc g (parameter_constraints_main cF (by omega)) (h_eval_split cF (by omega)) (h_pow_le_9 cF (by omega)) hT
    ε Θ m κ hε epsilon_minus_one_mem hη hκ hmn h_m_le_theta kappa_le_theta h_param_16 h_r_bound_le_qy hΘ (intro_hypothesis_4 complex_valued_function (by omega)) (defect_pow_le cF (by omega)) ϖ i₀ kl uniform_zero_bound exists_compatible_beta h_coeff_integrality hϖ val_lt_log kl_lower_bound
    N (hNF complex_valued_function (by omega) cF m (by omega) le_rfl) log_bound_26 m hm le_rfl
  have hsz' : ∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    intro x α
    refine (log_height_upper_bound_height_bounds_and_monotonicity x α).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) (by positivity))
      (pow_le_pow_right₀ h_card_le_m (by omega)) (by positivity) (by positivity)
    exact_mod_cast (show complex_valued_function ≤ C by omega)
  refine ⟨𝓔, h_empty, hinj, hsz', fun R hR1 valuation_compat => ?_⟩
  have h_weight_times_theta : (ϖ : ℝ) * Θ ^ complex_valued_function ≤ R :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_defect_lower_bound (by omega)) ϖ.2) hR1
  obtain ⟨eventually_near_zero, hsupp⟩ := cubic_diophantine_bound_for_helper_fn R h_weight_times_theta valuation_compat
  have hsn_consequence : ∀ j, j ≤ c → sc.T ^ j ≤ N := fun j hj => (pow_le_pow_right₀ analytic_approx hj).trans h_degree_le_n
  have h_infimum_bound_3 := infimum_related_value C K₀ (by omega) (by omega) (w := w) (𝓔 := 𝓔) (parameter_constraints_main K₀ (by omega)) hT hε hκ h_m_le_theta kappa_le_theta hΘ h_c_le_theta
    (defect_pow_le K₀ (by omega)) hϖ hR1 valuation_compat hinj hsz' log_bound_26 (hsn_consequence K₀ (by omega))
  refine ⟨eventually_near_zero, h_infimum_bound_3, ?_⟩
  intro N₁ _ hN₁ hN₁' ζ hζ
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have height_eq_one_when_in_ring : sc.T ≤ t := ht ▸ Nat.le_ceil _
  have height_of_finite_family_nonneg : t ≠ 0 := by rw [ht]; exact (Nat.ceil_pos.mpr valuation_subring_integral).ne'
  have height_of_pair_u_one : (t : ℝ) ≤ sc.T ^ 2 := by
    have h := Nat.ceil_lt_add_one valuation_subring_integral.le
    rw [← ht] at h
    nlinarith only [h, sc.sc_T_lower_bound]
  have htp : ∀ a : ℕ, sc.T ^ a ≤ (t : ℝ) ^ a ∧ (t : ℝ) ^ a ≤ sc.T ^ (2 * a) := fun a =>
    ⟨pow_le_pow_left₀ valuation_subring_integral.le height_eq_one_when_in_ring a, by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) height_of_pair_u_one a⟩
  have one_le_pow_7 : ∀ j, j ≤ c → (N₁ : ℝ) * sc.T ^ j ≤ N := by
    intro j hj
    calc (N₁ : ℝ) * sc.T ^ j ≤ (N₁ : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) * sc.T ^ c :=
          mul_le_mul (le_mul_of_one_le_right (Nat.cast_nonneg _) p_eq_maximal_ideal) (pow_le_pow_right₀ analytic_approx hj) (by positivity)
            (by positivity)
      _ = (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by ring
      _ ≤ N := hN₁
  have ratio_pow_bound : ∀ D : ℕ, D ≤ C → ∀ j r, j ≤ c → r ≤ m → ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ N₁ := by
    intro D hD j r hj hr
    calc ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ ((C : ℝ) / ε) ^ m * sc.T ^ c := by
          refine mul_le_mul ?_ (pow_le_pow_right₀ analytic_approx hj) (by positivity) (by positivity)
          calc ((D : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r := by gcongr <;> exact_mod_cast hD
            _ ≤ ((C : ℝ) / ε) ^ m := pow_le_pow_right₀ c_plus_eps_pos hr
      _ ≤ N₁ := hN₁'
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = N₁ * t ^ (cN + 11) := ⟨_, rfl⟩
  haveI : NeZero Q := ⟨by rw [hQ]; exact Nat.mul_ne_zero (NeZero.ne N₁) (pow_ne_zero _ height_of_finite_family_nonneg)⟩
  have hq_bound : ∀ j, j ≤ cN + 11 → (N₁ : ℝ) * sc.T ^ j ≤ Q := by
    intro j hj
    rw [hQ]
    push_cast
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ analytic_approx hj).trans (htp _).1) (by positivity)
  have h_log_bound_24 : (Q : ℝ) ≤ N₁ * sc.T ^ (2 * (cN + 11)) := by
    rw [hQ]
    push_cast
    exact mul_le_mul_of_nonneg_left (htp _).2 (by positivity)
  have h_sign_map : (Q : ℝ) * sc.T ^ 10 ≤ N := by
    calc (Q : ℝ) * sc.T ^ 10 ≤ N₁ * sc.T ^ (2 * (cN + 11)) * sc.T ^ 10 := by gcongr
      _ = N₁ * sc.T ^ (2 * (cN + 11) + 10) := by ring
      _ ≤ N := one_le_pow_7 _ (by omega)
  have h_q_le_n : (Q : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ analytic_approx)) h_sign_map
  have n1_le_q : (N₁ : ℝ) ≤ Q := by simpa using hq_bound 0 (by omega)
  have h_log_eq : Real.log Q ≤ Θ := (Real.log_le_log (lattice_sieve_indicator_bounds.nat_cast_positive Q) h_q_le_n).trans log_bound_26
  have h_log_nonneg_26 : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ) := h_log_eq.trans eval_mod_p_zero
  obtain ⟨τ, tau_def_proof⟩ : ∃ τ : ℝ, τ = ((κ * (m + 1) : ℕ) : ℝ) / sc.T ^ 11 := ⟨_, rfl⟩
  have h_t_pow_bound_4 : 0 < sc.T ^ 11 := by positivity
  have h_tau0_nonneg : 0 ≤ τ := by rw [tau_def_proof]; positivity
  have h_kappa_bound_4 : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ 11 :=
    kappa_m1_bound.trans ((defect_pow_le 3 (by omega)).trans (le_self_pow₀ analytic_approx (by norm_num)))
  have hτ₁ : τ ≤ 1 := by rw [tau_def_proof]; exact (div_le_one h_t_pow_bound_4).mpr h_kappa_bound_4
  have h_tau_2 : ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q := by
    rw [tau_def_proof, div_mul_eq_mul_div, le_div_iff₀ h_t_pow_bound_4]
    calc ((κ * (m + 1) * N₁ : ℕ) : ℝ) * sc.T ^ 11 = ((κ * (m + 1) : ℕ) : ℝ) * ((N₁ : ℝ) * sc.T ^ 11) := by
          push_cast; ring
      _ ≤ ((κ * (m + 1) : ℕ) : ℝ) * Q := mul_le_mul_of_nonneg_left (hq_bound 11 (by omega)) (by positivity)
  have h_tau_in_s : τ * Θ ^ C ≤ 1 := by
    rw [tau_def_proof, div_mul_eq_mul_div, div_le_one h_t_pow_bound_4]
    calc ((κ * (m + 1) : ℕ) : ℝ) * Θ ^ C ≤ Θ ^ 3 * Θ ^ C := by gcongr
      _ = Θ ^ (C + 3) := by ring
      _ ≤ sc.T := defect_pow_le _ (by omega)
      _ ≤ sc.T ^ 11 := le_self_pow₀ analytic_approx (by norm_num)
  have hkp := lattice_sieve_indicator_bounds.bounded_expression_upper_two h_tau0_nonneg hτ₁ h_tau_in_s
  have h_s_ge_ten : ((10 : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ := by
    have h := ratio_pow_bound 10 (by omega) c m le_rfl le_rfl
    push_cast at h
    exact h
  have nonvanishing_log_witness : Real.log N₁ ≤ sc.T / 4 :=
    (Real.log_le_log (lattice_sieve_indicator_bounds.nat_cast_positive N₁) n1_le_q).trans (by linarith only [h_log_eq, theta_pow_four_pos])
  have h_s_q_le_eta : lattice_sieve_indicator_bounds.zeta_root_condition w sc g i₀ kl uniform_zero_bound m Q :=
    hsup c (by omega) w sc g (parameter_constraints_main cs_property (by omega)) zero_le_w_mul_d hG he hT Θ ε i₀ kl uniform_zero_bound m hΘ h_scaled_bound_le_threshold hY hε epsilon_minus_one_mem h_param_16 hη exists_compatible_beta h_coeff_integrality val_lt_log
      kl_lower_bound hmn Q (h_s_ge_ten.trans n1_le_q) (by linarith only [h_log_eq, theta_pow_four_pos])
  have hsq : lattice_sieve_indicator_bounds.zeta_root_condition w sc g i₀ kl uniform_zero_bound m N₁ :=
    hsup c (by omega) w sc g (parameter_constraints_main cs_property (by omega)) zero_le_w_mul_d hG he hT Θ ε i₀ kl uniform_zero_bound m hΘ h_scaled_bound_le_threshold hY hε epsilon_minus_one_mem h_param_16 hη exists_compatible_beta h_coeff_integrality val_lt_log
      kl_lower_bound hmn N₁ h_s_ge_ten nonvanishing_log_witness
  have h0 : ∀ obtain_laurent : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc Q (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (obtain_laurent α)) →
      Le (shift_modular (𝓔 := 𝓔) (N₁ := Q)) (filter_refinement (w := w) 𝓔 N ϖ R)
        (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (obtain_laurent α).toapproximation_data_field_sieve_construction)) ((complex_valued_function : ℝ) * (m : ℝ) ^ 2 * √(ε * κ)) :=
    fun obtain_laurent zeta_nonneg => hsupp Q h_sign_map ((ratio_pow_bound complex_valued_function (by omega) cF m (by omega) le_rfl).trans n1_le_q)
      (fun α Q₀ _ h₁ h₂ => lattice_sieve_indicator_bounds.nonempty_under_log_constraints h_coeff_integrality le_rfl h_s_q_le_eta α Q₀ h₁ h₂) obtain_laurent zeta_nonneg
  have w_pos_seven := lattice_sieve_indicator_bounds.coefficient_in_unit_interval sc 7
  have hbase : 0 ≤ (complex_valued_function : ℝ) * (m : ℝ) ^ 2 * √(ε * κ) := by positivity
  have hk : ∀ k, k < m → ∀ ζ₂ : ∀ β : is_norm_on_R2 κ k, structure_with_cell_distance_bound w sc N₁ (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound β), (∀ β, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ₂ β)) →
      Le (add_zmod_contribution (k := k) 𝓔 N (N₁ := N₁)) (filter_refinement (w := w) 𝓔 N ϖ R)
        (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle ((m - k : ℕ) : ℝ≥0)) (approximation_data_field_sieve_construction.smul ((4 * m + k : ℕ) : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun β => (ζ₂ β).toapproximation_data_field_sieve_construction)))
        (((consistency_on_inl : ℝ) + hilbert_irreducibility_condition) * ((complex_valued_function : ℝ) * (m : ℝ) ^ 2 * √(ε * κ) + (m + 1) * zmod_equidistribution_main.sieve_decay_power sc 7)) := by
    intro k final_assembly_result ζ₂ hζ₂
    have h_iterate_bound_5 : 0 ≤ ((m : ℝ) + 1) * zmod_equidistribution_main.sieve_decay_power sc 7 := by have := w_pos_seven.1; positivity
    rcases Nat.eq_zero_or_pos k with rfl | from_membership
    · have h := sieve_indicator_bound C K₀ (by omega) (by omega) (w := w) (𝓔 := 𝓔) (kl := kl) (uniform_zero_bound := uniform_zero_bound) (parameter_constraints_main K₀ (by omega)) hT hε hκ
        h_m_le_theta kappa_le_theta hΘ h_c_le_theta (defect_pow_le K₀ (by omega)) hϖ hR1 valuation_compat hinj hsz' log_bound_26 (hsn_consequence K₀ (by omega)) theta_power_bound_2 hm
        (one_le_pow_7 K₀ (by omega)) h_infimum_bound_3 ζ₂ hζ₂
      refine matrix_word_data.le_monotone_in_delta h ?_
      have h_param_14 : (hilbert_irreducibility_condition : ℝ) ≤ (consistency_on_inl : ℝ) + hilbert_irreducibility_condition := le_add_of_nonneg_left (Nat.cast_nonneg consistency_on_inl)
      exact mul_le_mul h_param_14 (le_add_of_nonneg_left hbase) h_iterate_bound_5 (by positivity)
    · have h_km_pos : (k : ℝ) ≤ m := by exact_mod_cast final_assembly_result.le
      have h := lattice_sieve_indicator_bounds.apply_rank_reduction         hFs hrank (c := c) (K₀ := K₀) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) spectrum_map_comp (parameter_constraints_main K₀ (by omega)) (h_eval_split cF (by omega)) (h_pow_le_9 cF (by omega)) hT hε epsilon_minus_one_mem hη hκ h_kappa_ge_one hmn
        h_m_le_theta kappa_le_theta h_param_16 h_r_bound_le_qy hΘ h_c_le_theta (defect_pow_le K₀ (by omega)) theta_power_bound_2 exists_compatible_beta h_coeff_integrality hϖ val_lt_log kl_lower_bound hinj hsz' log_bound_26 (hsn_consequence K₀ (by omega)) hR1 valuation_compat
        h_infimum_bound_3 hN₁ (ratio_pow_bound complex_valued_function (by omega) cF k (by omega) final_assembly_result.le) hsq from_membership final_assembly_result ζ₂ hζ₂
      refine matrix_word_data.le_monotone_in_delta h ?_
      have cone_element_from_finset : (consistency_on_inl : ℝ) ≤ (consistency_on_inl : ℝ) + hilbert_irreducibility_condition := le_add_of_nonneg_right (Nat.cast_nonneg hilbert_irreducibility_condition)
      exact mul_le_mul cone_element_from_finset (by gcongr) (by positivity) (by positivity)
  obtain ⟨ζ₁, hζ₁⟩ : ∃ ζ₁ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc Q (lattice_sieve_indicator_bounds.iterative_threshold_construction g i₀ kl uniform_zero_bound m m α.2), ∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ₁ α) := by
    choose ζ₁ hζ₁ using fun α : is_norm_on_R2 κ m => lattice_sieve_indicator_bounds.existence_of_special_element_lattice_sieve_indicator_bounds (kl := kl) h_coeff_integrality h_s_q_le_eta m α.2
    exact ⟨ζ₁, hζ₁⟩
  have h_defect_zero := lattice_sieve_indicator_bounds.inductive_step_error_bound hmn h_coeff_integrality hT sieve_card_bound hcard h_s_q_le_eta hsq (hq_bound 10 (by omega)) h_log_nonneg_26 h_infimum_bound_3 h_tau0_nonneg hτ₁ h_tau_2
    h0 hk m le_rfl ζ₁ hζ₁
  have hfin := hmono hT hmn h_coeff_integrality sieve_card_bound h_s_q_le_eta (hq_bound cN (by omega)) h_log_nonneg_26 ζ₁ ζ hζ₁ hζ h_defect_zero h_infimum_bound_3 h_tau0_nonneg hτ₁ h_tau_2
  refine matrix_word_data.le_monotone_in_delta hfin ?_
  have h_approx_bound_15 := lattice_sieve_indicator_bounds.scaled_coefficient_power_bound (sc := sc) (k := 6) (by norm_num)
  have e2_intertwining := lattice_sieve_indicator_bounds.scaled_coefficient_power_bound (sc := sc) (k := 2) (by norm_num)
  have six_p_factorization := (lattice_sieve_indicator_bounds.coefficient_in_unit_interval sc 6).1
  have h_coeff_le_one := (lattice_sieve_indicator_bounds.coefficient_in_unit_interval sc 2).1
  have h_sum_bound_24 : √((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have hx1 : (1 : ℝ) ≤ ((κ * (m + 1) : ℕ) : ℝ) := by
      push_cast
      nlinarith only [h_kappa_ge_one, hm1]
    have h3 : Θ ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
      have h := lattice_sieve_indicator_bounds.power_bound_from_exponent (j := 3) (r := 2000) h_defect_lower_bound h_scaled_bound_le_threshold (by norm_num) (by omega)
      norm_num at h ⊢
      exact h
    calc √((κ * (m + 1) : ℕ) : ℝ) ≤ √(((κ * (m + 1) : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hx1])
      _ = ((κ * (m + 1) : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
      _ ≤ Θ ^ 3 := kappa_m1_bound
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := h3
  have reduction_coordinate_height_dichotomy : zmod_equidistribution_main.sieve_decay_power sc 6 * √((κ * (m + 1) : ℕ) : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left h_sum_bound_24 six_p_factorization.le).trans h_approx_bound_15
  have h2 : zmod_equidistribution_main.sieve_decay_power sc 2 * √((κ * (m + 1) : ℕ) : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left h_sum_bound_24 h_coeff_le_one.le).trans e2_intertwining
  have complex_bound_le_c : 2 * (complex_valued_function : ℝ) + 2 * ((consistency_on_inl : ℝ) + hilbert_irreducibility_condition) * ((complex_valued_function : ℝ) + 2) + 632 ≤ C := by
    have h : 2 * complex_valued_function + 2 * (consistency_on_inl + hilbert_irreducibility_condition) * (complex_valued_function + 2) + 632 ≤ C := by
      rw [hC, hA]
      linarith only []
    exact_mod_cast h
  exact lattice_sieve_indicator_bounds.algebraic_inequality_for_error complex_bound_le_c hm1 hs1 w_pos_seven.1.le w_pos_seven.2 (by positivity) reduction_coordinate_height_dichotomy (by positivity) h2 (Real.sqrt_nonneg _) hkp

end spectral_character_approximation.pairing_pattern_structure
