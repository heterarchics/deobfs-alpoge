module
public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.complexity_bound_proof
public import Proofs.sieve_estimate_constants
public import Proofs.sieve_existence_theorem
public import Proofs.sieve_estimate_transport
public import Proofs.predicate_monotonicity
public import Proofs.piecewise_linear_weight_sums
public import Proofs.admissible_function_sieve
public import Proofs.step_function_bounds_2
public import Proofs.weight_decomposition
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.free_lattice_independence
public import Proofs.volume_exponential_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates.main_existence_framework.volume_exponential_bounds

open Classical

set_option maxHeartbeats 800000 in
theorem main_existence_bound_main_existence_framework_2 (hH : uniform_nonempty_property) (hT : spectral_character_approximation.pairing_pattern_structure.main_complexity_bound_statement) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
    ∀ A : ℝ, 0 ≤ A → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m r : ℕ) (G : Type) [Fintype G] [DecidableEq G]
      (κ : ℕ) (g : G × Fin κ → ℤ → ℕ) (ε₁ : ℝ) (side eq e₁ : ℕ) (D R o ε U δ X : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → 1 ≤ x → threshold_conditions c Θ sc h η (Fintype.card (G × Fin κ)) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 → C ≤ Θ →
    1 ≤ r → r ≤ m → (m : ℝ) ≤ sc.n → exponential_growth_condition η m g → Nonempty G →
    0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ → κ = ⌈ε₁⁻¹ ^ 2⌉₊ →
    side ≤ eq + 4 * sc.n → (2 : ℝ) ^ eq * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ 2 ^ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ eq →
    (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * sc.T ^ (2 * c) ≤ 2 ^ eq →
    (C / ε₁) ^ (2 * r) * sc.T ^ c ≤ 2 ^ e₁ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ 2 ^ e₁ →
    1 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * sc.T → 0 ≤ X →
    D ≤ h * (∑ α, grid_function_type.wt (grid_function_type.exists_J_prime_halved (g α)) η m 0 (log_threshold_exponent η)) * (side * Real.log 2) +
      h * Fintype.card (G × Fin κ) * X →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ ε → ε ≤ 1 → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    approximation_data_structure_sieve_construction_estimates w sc h η (G × Fin κ) g (2 ^ side) D R o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (solution_data_structure_sieve_construction_estimates w sc h η ((G × Fin κ) × Fin (r + 1)) (2 ^ eq) (2 ^ e₁)
      (fun α => piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (fun α => exponential_decay_weight r η ⌊Real.log ε₁ / η⌋ α.2) (1 / 2) (1 / 2)
      (h * (∑ α : (G × Fin κ) × Fin (r + 1), grid_function_type.wt (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) η m 0 (log_threshold_exponent η)) *
          (eq * Real.log 2) +
        C * h * Fintype.card ((G × Fin κ) × Fin (r + 1)) * (X + sc.n ^ 2))
      (Θ ^ C) (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ)))
      (C * Real.sqrt ((m + 1) * Fintype.card ((G × Fin κ) × Fin (r + 1))))
      (C * ε + C * r ^ 2 * o + Θ ^ (-A)) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
      (C * δ + C * r ^ 2 * o + Θ ^ (-A)) (C * r ^ 3 * Real.sqrt ε₁ + C * r ^ 2 * o + zmod_equidistribution_main.sieve_decay_power sc 9)
      (sc.T ^ (1 / 1000 : ℝ)) 100 (C / sc.T)) := by
  obtain ⟨term_coxbla, C₂, h_entropy_bound, hK2⟩ := transformed_Y_entropy_bound hH
  obtain ⟨h_composition, h_one_le_pow_2⟩ := main_existence_theorem_sieve_construction_estimates_3 hH hT
  obtain ⟨h_main_exists, residue_ring_hom⟩ := main_sieve_bound_theorem hH hT
  refine ⟨max term_coxbla (max h_composition h_main_exists), fun ce hce => ?_⟩
  have w_le_ce : term_coxbla ≤ ce := le_trans (le_max_left _ _) hce
  have h_w_le_ce : h_composition ≤ ce := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce
  have h_le_trans_3 : h_main_exists ≤ ce := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce
  obtain ⟨c₂, sub_ideal⟩ := hK2 ce w_le_ce
  obtain ⟨C₃, h_c3_exists, h_mul_le_bound_3⟩ := h_one_le_pow_2 ce h_w_le_ce
  obtain ⟨C₄, c_four_ge_one, c₄, c4_existence⟩ := residue_ring_hom ce h_le_trans_3
  obtain ⟨C', h_c_bound_2, h_upper_bound_4, h_max_bound⟩ : ∃ C' : ℝ, C₂ ≤ C' ∧ C₃ ≤ C' ∧ C₄ ≤ C' :=
    ⟨max C₂ (max C₃ C₄), le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have h_witness_cond : 1 ≤ C' := le_trans h_entropy_bound h_c_bound_2
  refine ⟨3 * C' + 8, by linarith, fun C hC A hA => ?_⟩
  obtain ⟨c₃, h_witness_c3⟩ := h_mul_le_bound_3 A
  refine ⟨8 * (c₂ + c₃ + c₄), fun c hc => ?_⟩
  intro Θ B x w sc h η m r G _ _ κ g ε₁ side eq e₁ D R o ε U δ X hSE hx hSt derivation_valuation_transfer_from_hypotheses h_c_le_theta hr hrm hmn hg hG hε₁ h_transfer_5
    term_dezeyl hκ depth_bound_hypothesis house_pow_le_pow_house log_pow_eq hq' h_le_trans hq₁ h_in_weight_le hR1 h_poly_eval_zero_2 hD0 h_d_in_adjoin hX h_obtain_mid h_o_nonneg ho hε0 epsilon_minus_one_mem hδ extension_defect threshold_bound_indexing_construction S
  have hΘ : 100 ≤ Θ := hSt.ge
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have analytic_approx : 1 ≤ sc.T := le_trans (one_le_pow₀ h_defect_lower_bound) hSt.pow_le
  have norm_le_one_2 : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) hSE.t_pow_le_h
  have hη := hSt.coeff_at_shifted_index
  have eta_bound := hSt.eta_le_s_neg_three
  have h_mem_t : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) norm_le_one_2
  have h_log_nonneg_30 : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_log_abs_norm : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log (by linarith) h_mem_t) hSt.hT
  have h_nonneg_expression : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hε₁) 2)
  haveI kernel_nonzero_2 : Nonempty (G × Fin κ) := by obtain ⟨g_at_base⟩ := hG; exact ⟨(g_at_base, ⟨0, h_nonneg_expression⟩)⟩
  have h_one_le_rpow_2 : (1 : ℝ) ≤ Fintype.card (G × Fin κ) := by exact_mod_cast Fintype.card_pos
  have h_card_le_theta : (Fintype.card (G × Fin κ) : ℝ) ≤ Θ := hSt.names
  have hcard : Fintype.card ((G × Fin κ) × Fin (r + 1)) = Fintype.card (G × Fin κ) * (r + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrn : (r : ℝ) ≤ sc.n := le_trans (by exact_mod_cast hrm) hmn
  have h_log_two_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_log_two_gt : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h_pow_three_le : (3 : ℝ) ^ r ≤ 2 ^ side := by
    have a1 : (1 : ℝ) ≤ 2 ^ eq := one_le_pow₀ (by norm_num)
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
    have a_le_t_minus_invR_times_J_with_Q : (0 : ℝ) ≤ 3 ^ r := by positivity
    calc (3 : ℝ) ^ r ≤ 2 ^ eq * 3 ^ r := le_mul_of_one_le_left a_le_t_minus_invR_times_J_with_Q a1
      _ ≤ 2 ^ eq * 3 ^ r * (r + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ 2 ^ eq * 3 ^ r * (r + 1) * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) a3
      _ ≤ 2 ^ side := house_pow_le_pow_house
  have h_constants_bound : 1 ≤ Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by norm_num))
  have r_le_theta : (r : ℝ) ≤ Θ := by
    have a := Real.log_le_log (by positivity) h_pow_three_le
    rw [Real.log_pow, Real.log_pow] at a
    have b : (r : ℝ) * 1 ≤ r * Real.log 3 := mul_le_mul_of_nonneg_left h_constants_bound (Nat.cast_nonneg r)
    linarith
  have h_le_6 : C' ≤ Θ := by linarith
  have h_theta_le_bound : Θ ≤ C' * Θ ^ 7 := by
    have a : Θ ≤ Θ ^ 7 := by
      calc Θ = Θ ^ 1 := (pow_one _).symm
        _ ≤ Θ ^ 7 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
    have b : Θ ^ 7 ≤ C' * Θ ^ 7 := le_mul_of_one_le_left (by positivity) h_witness_cond
    linarith
  have hensel_result : 0 ≤ C' * Θ ^ 7 := by linarith
  have c_pow_seven_le_pow : C' * Θ ^ 7 ≤ Θ ^ 8 := by
    calc C' * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right h_le_6 (by positivity)
      _ = Θ ^ 8 := by ring
  have hN2 : ((Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
    rw [hcard]; push_cast
    have a : (Fintype.card (G × Fin κ) : ℝ) * ((r : ℝ) + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h_card_le_theta (by linarith) (by positivity) h_cast_nonneg_4
    have b : Θ ≤ Θ ^ 2 := le_self_pow₀ h_defect_lower_bound (by norm_num)
    linarith only [a, b]
  have matrix_reduction : ∀ c' : ℕ, 8 * c' ≤ c →
      threshold_conditions c' (C' * Θ ^ 7) sc h η (Fintype.card ((G × Fin κ) × Fin (r + 1))) := by
    intro c' hc'
    refine ⟨by linarith, ?_, ?_, by linarith [hSt.eta], by linarith [hSt.param_b_n_k_product], by linarith [hSt.hT], hη, eta_bound,
      hSt.h_threshold_8⟩
    · calc (C' * Θ ^ 7) ^ c' ≤ (Θ ^ 8) ^ c' := pow_le_pow_left₀ hensel_result c_pow_seven_le_pow c'
        _ = Θ ^ (8 * c') := by rw [← pow_mul]
        _ ≤ Θ ^ c := pow_le_pow_right₀ h_defect_lower_bound hc'
        _ ≤ sc.T := hSt.pow_le
    · have a : Θ ^ 3 ≤ Θ ^ 7 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
      have b : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
        calc 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Θ)
          _ = Θ ^ 3 := by ring
      have d : Θ ^ 7 ≤ C' * Θ ^ 7 := le_mul_of_one_le_left (by positivity) h_witness_cond
      linarith
  have sieve_monotone : ∀ c' : ℕ, c' ≤ c → sieve_bootstrap_existence.sieve_certificate_structure ce c' B x sc h := fun c' hc' => main_sieve_estimate.grid_index_bounds.predicate_monotone_in_c_grid_index_bounds hx hc' hSE
  have hP0 : 0 ≤ 2 / 5 * h * C' * Θ ^ 6 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (pow_nonneg h_cast_nonneg_4 6)
  obtain ⟨sign_order_encard_bounds, h_remaining_23, h_extra_15⟩ : ∃ sign_order_encard_bounds : ℕ, 2 / 5 * h * C' * Θ ^ 6 ≤ sign_order_encard_bounds ∧ (sign_order_encard_bounds : ℝ) ≤ 2 / 5 * h * C' * Θ ^ 6 + 1 :=
    ⟨⌈2 / 5 * h * C' * Θ ^ 6⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one hP0).le⟩
  have h_log_pos_6 : 0 ≤ Real.log ((2 ^ side : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)
  have log_two_le_theta : Real.log ((2 ^ side : ℕ) : ℝ) ≤ Θ := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]; rw [Real.log_pow]; exact log_pow_eq
  have hlq : Real.log ((2 ^ side : ℕ) : ℝ) ≤ C' * Θ ^ 7 := le_trans log_two_le_theta h_theta_le_bound
  have hrc : ∀ index_type_d : ℝ, 1 ≤ index_type_d → index_type_d ≤ C' →
      index_type_d * r ^ 2 * (R + Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)) * Real.log ((2 ^ side : ℕ) : ℝ)) *
          Real.log sc.T) * (2 / 5 * h) ≤ sign_order_encard_bounds ∧ (sign_order_encard_bounds : ℝ) ≤ 2 / 5 * h * (C' * Θ ^ 7) ^ index_type_d := fun index_type_d h1 h2 =>
    volume_and_exponential_bound h1 h2 hΘ norm_le_one_2 (Nat.cast_nonneg r) r_le_theta (by linarith) h_poly_eval_zero_2 (Nat.cast_nonneg _) hN2 h_log_pos_6 log_two_le_theta h_log_nonneg_30
      h_log_abs_norm h_remaining_23 h_extra_15
  have norm_inv_two_rat_le_one : ((2 ^ eq : ℕ) : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ ((2 ^ side : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]; exact house_pow_le_pow_house
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  have hc₂ : c₂ ≤ c := by omega
  have hc₃ : c₃ ≤ c := by omega
  have hc₄ : c₄ ≤ c := by omega
  have pow_eq_tau : ∀ c' : ℕ, c' ≤ c → (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := fun c' hc' =>
    pow_le_pow_right₀ (le_trans analytic_approx h_mem_t) hc'
  obtain ⟨h_decomp_witness, -, h_encard_bound_2, h_obtained_result⟩ := sub_ideal (C' * Θ ^ 7) B x w sc h η m r (G × Fin κ) g (2 ^ side) (2 ^ eq) sign_order_encard_bounds D R o ε
    U δ (sieve_monotone c₂ hc₂) (matrix_reduction c₂ (by omega)) hr hrm hmn hg norm_inv_two_rat_le_one hlq (hrc C₂ h_entropy_bound h_c_bound_2).1 (hrc C₂ h_entropy_bound h_c_bound_2).2 hD0
    h_d_in_adjoin hR1 kernel_nonzero_2 h_o_nonneg ho hδ hUT S
  have h_power_bound : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₃ ≤ ((2 ^ eq : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rcases le_or_gt 0 (sc.Y ^ (3 * sc.n)) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_eq_tau c₃ hc₃) hY) hq'
    · have : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₃ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) eq]
  obtain ⟨h_exists_15, h_bound_94⟩ := h_witness_c3 (C' * Θ ^ 7) B x w sc h η m r (G × Fin κ) g (2 ^ side) (2 ^ eq) sign_order_encard_bounds D R o ε U δ
    (sieve_monotone c₃ hc₃) (matrix_reduction c₃ (by omega)) hr hrm hmn hg hη eta_bound norm_inv_two_rat_le_one hlq h_power_bound (hrc C₃ h_c3_exists h_upper_bound_4).1
    (hrc C₃ h_c3_exists h_upper_bound_4).2 hε0 epsilon_minus_one_mem hD0 h_d_in_adjoin hR1 kernel_nonzero_2 h_o_nonneg ho hδ extension_defect threshold_bound_indexing_construction S
  have nonarch_absval_prop : C₄ ≤ C := by linarith
  have h_step_result_3 : (1 : ℝ) ≤ ((κ * r : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have product_le_bound : ((2 ^ e₁ : ℕ) : ℝ) * C₄ ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C₄) * sc.T ^ (2 * c₄) ≤
      ((2 ^ eq : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have a1 : C₄ ^ (2 * r) ≤ C ^ (2 * r) := pow_le_pow_left₀ (by linarith) nonarch_absval_prop _
    have a2 : ((κ * r : ℕ) : ℝ) ^ (2 * C₄) ≤ ((κ * r : ℕ) : ℝ) ^ (2 * C) :=
      Real.rpow_le_rpow_of_exponent_le h_step_result_3 (by linarith)
    have a3 : sc.T ^ (2 * c₄) ≤ sc.T ^ (2 * c) := pow_le_pow_right₀ analytic_approx (by omega)
    refine le_trans ?_ h_le_trans
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left a1 (by positivity)) a2
      (Real.rpow_nonneg (by linarith) _) (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))) a3
      (by positivity) ?_
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) (Real.rpow_nonneg (by linarith) _)
  have h_bound_10 : (C₄ / ε₁) ^ (2 * r) * sc.T ^ c₄ ≤ ((2 ^ e₁ : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have a1 : (C₄ / ε₁) ^ (2 * r) ≤ (C / ε₁) ^ (2 * r) :=
      pow_le_pow_left₀ (div_nonneg (by linarith) hε₁.le) (div_le_div_of_nonneg_right nonarch_absval_prop hε₁.le) _
    refine le_trans (mul_le_mul a1 (pow_le_pow_right₀ analytic_approx hc₄) (by positivity) ?_) hq₁
    exact pow_nonneg (div_nonneg (by linarith) hε₁.le) _
  have power_bound_18 : sc.Y ^ sc.n * (h * sc.T) ^ c₄ ≤ ((2 ^ e₁ : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_eq_tau c₄ hc₄) hY) h_in_weight_le
    · have : sc.Y ^ sc.n * (h * sc.T) ^ c₄ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) e₁]
  have h_k_bound_2 := c4_existence (C' * Θ ^ 7) B x w sc h η m r G κ g ε₁ (2 ^ side) (2 ^ eq) (2 ^ e₁) sign_order_encard_bounds D R o ε U δ
    (sieve_monotone c₄ hc₄) (matrix_reduction c₄ (by omega)) hr hrm hmn hg hη eta_bound hG hε₁ h_transfer_5 (le_trans term_dezeyl h_theta_le_bound) hκ norm_inv_two_rat_le_one hlq product_le_bound
    h_bound_10 power_bound_18 (hrc C₄ c_four_ge_one h_max_bound).1 (hrc C₄ c_four_ge_one h_max_bound).2 hD0 h_d_in_adjoin hR1 h_o_nonneg ho hδ hUT S
  have h_nu_not_mem : y_common_value S.st.y ≤ (ε + Real.sqrt (m + 1)) * Real.sqrt (Fintype.card (G × Fin κ)) :=
    st_y_bound hη (by linarith) analytic_approx hg hε0 S
  have h_nonneg_12 : 0 ≤ y_common_value S.st.y := by
    unfold y_common_value
    split_ifs
    · exact dist_nonneg
    · exact le_refl 0
  have theta_pow_pos : (C' * Θ ^ 7) ^ (-A) ≤ Θ ^ (-A) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) h_theta_le_bound (by linarith)
  have h_sqrt_pos : 0 ≤ Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1))) := Real.sqrt_nonneg _
  have hro : 0 ≤ (r : ℝ) ^ 2 * o := mul_nonneg (by positivity) h_o_nonneg
  have implication_chain : C₂ ≤ C := by linarith
  have valuation_bound_6 : C₃ ≤ C := by linarith
  refine ⟨⟨lift_and_scale_box_element r S.st.y (2 ^ eq) (Real.toNNReal (2 / 5 * h)) sign_order_encard_bounds, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine predicate_monotone_upper_predicate_height_bounds h_decomp_witness ?_ ?_ ?_
    · have a1 : (sign_order_encard_bounds : ℝ) / (2 / 5 * h) ≤ C' * Θ ^ 6 + 5 / 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have a2 : C' * Θ ^ 6 ≤ Θ ^ 7 := by
        calc C' * Θ ^ 6 ≤ Θ * Θ ^ 6 := mul_le_mul_of_nonneg_right h_le_6 (by positivity)
          _ = Θ ^ 7 := by ring
      have a3 : Θ ^ 7 + 5 ≤ Θ ^ 8 := by
        have choice_2_aI1_n1_le_k0_2T : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
        have choice_a_n1_bound : 1 ≤ Θ ^ 7 := one_le_pow₀ h_defect_lower_bound
        have card_le_two_pow_T : Θ ^ 8 = Θ * Θ ^ 7 := by ring
        linarith
      have a_le_t_minus_invR_times_J_with_Q : Θ ^ 8 ≤ Θ ^ C := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (by push_cast; linarith)
      linarith
    · have h_w_nonneg_2 : 0 ≤ ∑ α : G × Fin κ, grid_function_type.wt (grid_function_type.exists_J_prime_halved (g α)) η m 0 (log_threshold_exponent η) :=
        Finset.sum_nonneg fun α _ => weight_nonneg_counting_estimate_sieve _ hη.le _ _ _
      have h_sign_zmod2 : (∑ α : (G × Fin κ) × Fin (r + 1), grid_function_type.wt (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) η m 0 (log_threshold_exponent η)) =
          ((r : ℝ) + 1) / 2 * ∑ α : G × Fin κ, grid_function_type.wt (grid_function_type.exists_J_prime_halved (g α)) η m 0 (log_threshold_exponent η) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => wt_sum_weight_identity η m r hr (g α) (hg.1 α) 0 (log_threshold_exponent η)
      have hW : ∑ α : G × Fin κ, grid_function_type.wt (grid_function_type.exists_J_prime_halved (g α)) η m 0 (log_threshold_exponent η) ≤
          (Fintype.card (G × Fin κ) : ℝ) * sc.n := by
        have hk : (0 : ℤ) ≤ log_threshold_exponent η := Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
        have e1 := exp_times_eta_le_two hη eta_bound
        calc ∑ α : G × Fin κ, grid_function_type.wt (grid_function_type.exists_J_prime_halved (g α)) η m 0 (log_threshold_exponent η) ≤ ∑ _α : G × Fin κ, (sc.n : ℝ) := by
              refine Finset.sum_le_sum fun α _ => ?_
              have a := weight_exp_upper_bound (grid_function_type.exists_J_prime_halved (g α))
                (fun j k => by unfold grid_function_type.exists_J_prime_halved; split_ifs <;> simp) hη.le m hk
              have b := mul_le_mul_of_nonneg_left
                (by linarith : Real.exp (((log_threshold_exponent η : ℤ) : ℝ) * η) - 1 ≤ 1) (Nat.cast_nonneg (α := ℝ) m)
              linarith
          _ = (Fintype.card (G × Fin κ) : ℝ) * sc.n := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hs : side * Real.log 2 ≤ eq * Real.log 2 + 4 * sc.n * Real.log 2 := by
        have a : (side : ℝ) ≤ eq + 4 * sc.n := by exact_mod_cast depth_bound_hypothesis
        have b := mul_le_mul_of_nonneg_right a h_log_two_nonneg
        linarith
      have htc : sc.T ^ c₂ ≤ h := le_trans (pow_le_pow_right₀ analytic_approx hc₂) hSE.t_pow_le_h
      have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := by linarith
      have c2_nonneg : 0 ≤ C₂ := by linarith
      have c2_plus_3_le_c : C₂ + 3 ≤ C := by linarith
      have H := combined_inequality_bound_volume_exponential_bounds height_bound_with_discriminant_height_and_lattice_definitions h_w_nonneg_2 h_sign_zmod2 hW h_obtain_mid hs h_log_two_nonneg h_log_two_gt hX hr hrn (Nat.cast_nonneg m) hmn h_one_le_rpow_2
        hε0 epsilon_minus_one_mem h_nonneg_12 h_nu_not_mem c2_nonneg c2_plus_3_le_c htc
      refine le_trans H (le_of_eq ?_)
      rw [hcard]; push_cast; ring
    · have := mul_le_mul_of_nonneg_right implication_chain hro
      linarith
  · have a1 := nu_plus_one_sqrt_bound (Nat.cast_nonneg m) h_one_le_rpow_2 epsilon_minus_one_mem h_nu_not_mem
    have e2 : Real.sqrt ((m + 1) * (Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ)) =
        Real.sqrt (m + 1) * (Real.sqrt (Fintype.card (G × Fin κ)) * Real.sqrt ((r : ℝ) + 1)) := by
      rw [hcard]; push_cast
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    rw [e2]
    have hsr : Real.sqrt (r : ℝ) ≤ Real.sqrt ((r : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have choice_2_aI1_n1_le_k0_2T : Real.sqrt (r : ℝ) * (y_common_value S.st.y + 1) ≤
        Real.sqrt ((r : ℝ) + 1) * (3 * Real.sqrt ((m : ℝ) + 1) * Real.sqrt (Fintype.card (G × Fin κ))) :=
      mul_le_mul hsr a1 (by linarith) (Real.sqrt_nonneg _)
    have choice_a_n1_bound := mul_le_mul_of_nonneg_left choice_2_aI1_n1_le_k0_2T (by linarith : (0 : ℝ) ≤ C₂)
    have card_le_two_pow_T : 0 ≤ Real.sqrt ((m : ℝ) + 1) * (Real.sqrt (Fintype.card (G × Fin κ)) * Real.sqrt ((r : ℝ) + 1)) := by
      positivity
    have choice_complex_product_le := mul_le_mul_of_nonneg_right (by linarith : 3 * C₂ ≤ C) card_le_two_pow_T
    linarith
  · obtain ⟨ζ, hζ, hn⟩ := h_exists_15
    refine ⟨ζ, hζ, fun covering_property_fast_growing_bounds_algebraic log_height_nonneg => le_trans (hn covering_property_fast_growing_bounds_algebraic log_height_nonneg) ?_⟩
    have c1 : C₃ * ε ≤ C * ε := mul_le_mul_of_nonneg_right valuation_bound_6 hε0
    have c2 := mul_le_mul_of_nonneg_right valuation_bound_6 hro
    exact mul_le_mul_of_nonneg_right (by linarith) h_sqrt_pos
  · refine canonical_submodule_pair.mono_in_U_delta ?_ ?_ h_bound_94
    · have a : C₃ * (sc.n : ℝ) ≤ C * sc.n := mul_le_mul_of_nonneg_right valuation_bound_6 (Nat.cast_nonneg _)
      have b : (c₃ : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc₃) h_log_nonneg_30
      linarith
    · have a : C₃ * δ ≤ C * δ := mul_le_mul_of_nonneg_right valuation_bound_6 hδ
      have b := mul_le_mul_of_nonneg_right valuation_bound_6 hro
      linarith
  · intro ζ₁ hζ₁
    refine le_monotone_in_delta (h_k_bound_2 ζ₁ hζ₁) (mul_le_mul_of_nonneg_right ?_ h_sqrt_pos)
    have d1 := mul_le_mul_of_nonneg_right nonarch_absval_prop (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 3 * Real.sqrt ε₁)
    have d2 := mul_le_mul_of_nonneg_right nonarch_absval_prop hro
    linarith
  · exact monotone_predicate_height_bounds_3 h_obtained_result le_rfl (div_le_div_of_nonneg_right implication_chain (by linarith))

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework
