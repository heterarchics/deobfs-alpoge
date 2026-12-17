module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.complexity_bound_proof
public import Proofs.zmod_equidistribution
public import Proofs.free_lattice_independence
public import Proofs.asymptotic_error_bound
public import Proofs.divisor_function_construction

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.approximation_existence_and_power_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

theorem root_bound_from_power_norm_and_weighted_sum_bounds {Θ T : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (hc : 1000 ≤ c) (house_pow_le_pow_house : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  have hc' : (1000 : ℝ) ≤ c := by exact_mod_cast hc
  calc Θ = Θ ^ (1 : ℝ) := (Real.rpow_one Θ).symm
    _ ≤ Θ ^ ((c : ℝ) * (1 / 1000)) := Real.rpow_le_rpow_of_exponent_le hΘ (by linarith)
    _ = (Θ ^ c) ^ (1 / 1000 : ℝ) := by rw [Real.rpow_mul h0, Real.rpow_natCast]
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (pow_nonneg h0 c) house_pow_le_pow_house (by norm_num)

theorem negative_power_bound_approximation_existence_and_power_bounds {Θ T a : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (house_pow_le_pow_house : Θ ^ c ≤ T) (ha : 3 * a ≤ c) :
    T ^ (-(1 / 3 : ℝ)) ≤ Θ ^ (-a) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  have hpos : 0 < Θ ^ ((c : ℝ) * (1 / 3)) := Real.rpow_pos_of_pos (by linarith) _
  have hle : Θ ^ ((c : ℝ) * (1 / 3)) ≤ T ^ (1 / 3 : ℝ) := by
    rw [Real.rpow_mul h0, Real.rpow_natCast]
    exact Real.rpow_le_rpow (pow_nonneg h0 c) house_pow_le_pow_house (by norm_num)
  have valuation_subring_integral : 0 ≤ T := le_trans (pow_nonneg h0 c) house_pow_le_pow_house
  calc T ^ (-(1 / 3 : ℝ)) = (T ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg valuation_subring_integral _
    _ ≤ (Θ ^ ((c : ℝ) * (1 / 3)))⁻¹ := inv_anti₀ hpos hle
    _ = Θ ^ (-((c : ℝ) * (1 / 3))) := (Real.rpow_neg h0 _).symm
    _ ≤ Θ ^ (-a) := Real.rpow_le_rpow_of_exponent_le hΘ (by linarith)

theorem main_complex_estimate (hH : uniform_nonempty_property) (hT : spectral_character_approximation.pairing_pattern_structure.main_complexity_bound_statement) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
    ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (sign_order_encard_bounds : ℕ) (D R o ε U δ : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → threshold_conditions c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → exponential_growth_condition η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ sign_order_encard_bounds →
    (sign_order_encard_bounds : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ S : approximation_data_structure_sieve_construction_estimates w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      zmod_equidistribution_main.lwe_rounding_error_bound sc (fun α : σ₀ × Fin (r + 1) => (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2).iterative_join h η)
        (lift_and_scale_box_element r S.st.y q' (Real.toNNReal (2 / 5 * h)) sign_order_encard_bounds) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
        (C * δ + C * r ^ 2 * o + Θ ^ (-A)) := by
  obtain ⟨asymptotic_bound_2, hU⟩ := asymptotic_bound_existence.main_asymptotic_bound_theorem hH hT
  refine ⟨max asymptotic_bound_2 20, fun ce hce => ?_⟩
  obtain ⟨witness_8, hU⟩ := hU ce (le_of_max_le_left hce)
  obtain ⟨pi_form_sum, hE⟩ := asymptotic_bound_existence.main_theorem_nonempty_construction hH ce
  refine ⟨max witness_8 0, fun C hC A => ?_⟩
  obtain ⟨param_bound, hU⟩ := hU C (le_of_max_le_left hC) (A + 1)
  refine ⟨max (max param_bound pi_form_sum) (2500 + ⌈3 * |A| + 3⌉₊), fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ sign_order_encard_bounds D R o ε U δ graded_ring_inst matrix_reduction h1r hrm hmn h_intro_ctx h_cc_nonzero eta_le_one h_eq_q hlq hq' h_remaining_23 h_extra_15
    hε0 epsilon_minus_one_mem hD0 hD1 hR1 kernel_nonzero_2 h_o_nonneg h_eq_image h_delta_nonneg_3 extension_defect threshold_bound_indexing_construction S
  have valuation_compat_3 : 0 ≤ C := le_trans (le_max_right _ _) hC
  have hcU : param_bound ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have h_ce_upper : pi_form_sum ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have pow_le_house_pow : 2500 + ⌈3 * |A| + 3⌉₊ ≤ c := le_trans (le_max_right _ _) hc
  have c_lower_bound_4 : 2500 ≤ c := le_trans (Nat.le_add_right _ _) pow_le_house_pow
  have hermitian_matrix_eq : 3 * |A| + 3 ≤ (c : ℝ) := by
    have h1 : (3 * |A| + 3 : ℝ) ≤ (⌈3 * |A| + 3⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((2500 + ⌈3 * |A| + 3⌉₊ : ℕ) : ℝ) ≤ c := by exact_mod_cast pow_le_house_pow
    push_cast at h2
    linarith
  have h_ce_lower_bound : 20 ≤ ce := le_trans (le_max_right _ _) hce
  have h_theta_ge_100 : 100 ≤ Θ := matrix_reduction.ge
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have house_pow_le_pow_house : Θ ^ c ≤ sc.T := matrix_reduction.pow_le
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := le_trans (le_self_pow₀ h_defect_lower_bound (by omega)) house_pow_le_pow_house
  have analytic_approx : 1 ≤ sc.T := by linarith
  have valuation_subring_integral : 0 < sc.T := by linarith
  have theta_pow_bound_6 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := root_bound_from_power_norm_and_weighted_sum_bounds h_defect_lower_bound (by omega) house_pow_le_pow_house
  have hTi : zmod_equidistribution_main.sieve_condition sc := by
    refine ⟨?_, le_trans matrix_reduction.param_b_n_k_product theta_pow_bound_6, ?_⟩
    · calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := by rw [show (5000 : ℕ) = 2 * 2500 by norm_num, pow_mul]; norm_num
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) h_theta_ge_100 _
        _ ≤ Θ ^ c := pow_le_pow_right₀ h_defect_lower_bound c_lower_bound_4
        _ ≤ sc.T := house_pow_le_pow_house
    · rw [graded_ring_inst.minimal_poly_degree_equals_height, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg valuation_subring_integral.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx h_ce_lower_bound)
  have hσ : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans matrix_reduction.names theta_pow_bound_6
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_log_two_nonneg : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  intro Q _ hQq h_one_le_gr J
  have pi_eq_q : ∀ α, (q' : ℝ) * sc.T ^ 10 ≤ Q α := hQq
  haveI : Nonempty (σ₀ × Fin (r + 1)) := by
    obtain ⟨a⟩ := kernel_nonzero_2
    exact ⟨(a, 0)⟩
  obtain ⟨α₀, -, hα₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty Q
  set K : ℕ := ⌈sc.T ^ 4⌉₊ with hK
  have cumulative_implication : sc.T ^ 4 ≤ (K : ℝ) := Nat.le_ceil _
  have hK2 : (K : ℝ) ≤ 2 * sc.T ^ 4 := by
    have := Nat.ceil_lt_add_one (pow_nonneg valuation_subring_integral.le 4)
    have h1 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ analytic_approx
    rw [← hK] at this
    linarith
  have hK1 : (1 : ℝ) ≤ K := le_trans (one_le_pow₀ analytic_approx) cumulative_implication
  set Q₀ : ℕ := Finset.univ.sup Q * K with prod_monic
  have q_pos_2 : (0 : ℝ) < Q α₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α₀))
  have q0_eq_q0_alpha0 : (Q₀ : ℝ) = Q α₀ * K := by rw [prod_monic, hα₀]; push_cast; ring
  have h_q_le_q0 : (Q α₀ : ℝ) ≤ Q₀ := by rw [q0_eq_q0_alpha0]; nlinarith
  have q0_pos : (0 : ℝ) < Q₀ := lt_of_lt_of_le q_pos_2 h_q_le_q0
  haveI : NeZero Q₀ := ⟨by
    intro h0
    rw [h0] at q0_pos
    simp at q0_pos⟩
  have prime_le_pb : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ := by
    intro α
    have h1 : Q α ≤ Finset.univ.sup Q := Finset.le_sup (Finset.mem_univ α)
    have h2 : (Q α : ℝ) ≤ Q α₀ := by rw [← hα₀]; exact_mod_cast h1
    rw [q0_eq_q0_alpha0]
    exact mul_le_mul h2 cumulative_implication (pow_nonneg valuation_subring_integral.le 4) q_pos_2.le
  have h_log_bound_158 : Real.log Q₀ ≤ U - C * sc.n - c * Real.log sc.T + 5 * Real.log sc.T := by
    rw [q0_eq_q0_alpha0, Real.log_mul q_pos_2.ne' (by linarith)]
    have h1 := (h_one_le_gr α₀).2
    have h2 : Real.log (K : ℝ) ≤ Real.log (2 * sc.T ^ 4) := Real.log_le_log (by linarith) hK2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  have log_q0_bound : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : 0 ≤ C * sc.n := mul_nonneg valuation_compat_3 (Nat.cast_nonneg _)
    have h2 : (5 : ℝ) ≤ c := by
      have : (2500 : ℝ) ≤ c := by exact_mod_cast c_lower_bound_4
      linarith
    have h3 : 5 * Real.log sc.T ≤ c * Real.log sc.T := mul_le_mul_of_nonneg_right h2 h_log_abs_norm
    have h4 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
    linarith
  have scaled_bound : (q' : ℝ) * sc.T ^ 10 ≤ Q₀ := le_trans (pi_eq_q α₀) h_q_le_q0
  have log_lower_bound_4 : 3 * sc.n * Real.log sc.Y ≤ Real.log Q₀ :=
    le_trans (h_one_le_gr α₀).1 (Real.log_le_log q_pos_2 h_q_le_q0)
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have q_ne_zero_6 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have h_pow_le_q_3 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ := by
    exact le_trans hq' (le_trans (le_mul_of_one_le_right q_ne_zero_6 t_plus_s1_ne) scaled_bound)
  obtain ⟨J₀⟩ := hE c h_ce_upper Θ B x w sc h η m r σ₀ g graded_ring_inst matrix_reduction h1r hrm hmn h_intro_ctx h_cc_nonzero eta_le_one hTi Q₀ h_pow_le_q_3 log_q0_bound
  have h₀ := hU c hcU Θ B x w sc h η m r σ₀ g q q' sign_order_encard_bounds D R o ε U δ graded_ring_inst matrix_reduction h1r hrm hmn h_intro_ctx h_cc_nonzero eta_le_one h_eq_q hlq hq'
    h_remaining_23 h_extra_15 hε0 epsilon_minus_one_mem hD0 hD1 hR1 kernel_nonzero_2 h_o_nonneg h_eq_image h_delta_nonneg_3 extension_defect threshold_bound_indexing_construction hTi S Q₀ scaled_bound log_lower_bound_4 h_log_bound_158 J₀
  have hq4 : ∀ α, ((fun _ : σ₀ × Fin (r + 1) => q') α : ℝ) * sc.T ^ 4 ≤ Q α := by
    intro α
    have h1 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_left h1 q_ne_zero_6) (pi_eq_q α)
  have hd := zmod_equidistribution_main.action_transfer_le_property (Q₀ := fun _ : σ₀ × Fin (r + 1) => Q₀) (Q := Q) hTi hσ
    (lift_and_scale_box_element r S.st.y q' (Real.toNNReal (2 / 5 * h)) sign_order_encard_bounds) (fun _ => log_q0_bound) J₀ h₀ hq4 (fun α => prime_le_pb α) J
  refine matrix_word_data.le_monotone_in_delta hd ?_
  have he : zmod_equidistribution_main.sieve_decay_power sc 1 ≤ Θ ^ (-(A + 1)) := by
    have : zmod_equidistribution_main.sieve_decay_power sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by simp [zmod_equidistribution_main.sieve_decay_power]
    rw [this]
    exact negative_power_bound_approximation_existence_and_power_bounds h_defect_lower_bound house_pow_le_pow_house (by have := le_abs_self A; linarith)
  have hA : Θ ^ (-(A + 1)) ≤ Θ ^ (-A) / 100 := by
    rw [show -(A + 1) = -A + -1 by ring, Real.rpow_add (by linarith), Real.rpow_neg_one]
    have h1 : 0 ≤ Θ ^ (-A) := Real.rpow_nonneg (by linarith) _
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h_theta_ge_100) h1
  have hs : 0 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
  have h1 : 0 ≤ Θ ^ (-A) := Real.rpow_nonneg (by linarith) _
  exact mul_le_mul_of_nonneg_right (by linarith) hs

end spectral_character_approximation.sieve_construction_estimates.approximation_existence_and_power_bounds
