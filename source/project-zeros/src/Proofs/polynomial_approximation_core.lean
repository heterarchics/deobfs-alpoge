module
public import Proofs.weighted_sum_construction_3
public import Proofs.complexity_bound_proof
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.sieve_weight_fiber_bounds
public import Proofs.integral_smul_proportionality
public import Proofs.fiber_weight_sieve
public import Proofs.diophantine_approximation_sieve
public import Proofs.asymptotic_decay_bound
public import Proofs.weighted_integral_sum_proximity
public import Proofs.approximation_transfer_2
public import Proofs.geometric_grid_existence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.galois_compositum_lift
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure

theorem cast_congruence_preserves_component {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (h : a = b)
    (J : w.field_sieve_data sc q a) : (cast (congrArg (fun c => w.field_sieve_data sc q c) h) J).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction = J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := by
  subst h
  rfl

theorem main_theorem_polynomial_approximation_core (hTS : pairing_pattern_structure.main_complexity_bound_statement) (h_diff_implies_strict : additive_combinatorics_sieve.uniform_nonempty_property) (term_dcreeo : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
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
        (Θ ^ (-(A : ℝ)))) :
    ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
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
        (Θ ^ (-(A : ℝ))) := by
  obtain ⟨int_valuation_result, hF⟩ := term_dcreeo
  obtain ⟨dioph_approx, hR⟩ := sieve_weight_fiber_structure.main_diophantine_approximation_result_sieve_weight_fiber_structure h_diff_implies_strict
  refine ⟨max (max int_valuation_result dioph_approx) 2, ?_⟩
  intro ce hce A
  obtain ⟨C₁, c₁, h1⟩ := hF ce (by omega) (A + 1)
  obtain ⟨nat_matrix_to_real, h_transform_set⟩ := hR ce (by omega)
  obtain ⟨cF, h_main_hypothesis_4⟩ := canonical_submodule_pair.geometric_grid_existence.main_existence_theorem_geometric_grid_existence h_diff_implies_strict ce
  obtain ⟨pi_form_sum, hE⟩ := sieve_weight_fiber_structure.asymptotic_decay_bound A
  refine ⟨max C₁ 1, max (max (max c₁ nat_matrix_to_real) (max cF pi_form_sum)) 11, ?_⟩
  intro w sc g sieve_card_bound snd_2 hG h_omega_tends_zero h_pow_le_17 he Θ r hr1 hrn r_le_theta hΘ h_scaled_bound_le_threshold h_sep h_valuation_bound_14 hη ϖ i₀ hi₀ hK hϖ U n' h_finrank_sum hu_2 hU
    R hR1 valuation_compat q q' _ _ norm_inv_two_rat_le_one h_eq_q nonvanishing_log_representation hq' J J'
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith [sc.sc_T_lower_bound]
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := analytic_approx.trans sc.t_upper_bound
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_bound_122 : sc.T ≤ g.β := le_trans (le_self_pow₀ analytic_approx (by omega)) snd_2.2.2.1
  have beta_in_t : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hY : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg (by linarith [sieve_weight_fiber_structure.sieve_context_lower_bounds sc]) _
  have h_bound_for_k : ∀ k, k ≤ max (max (max c₁ nat_matrix_to_real) (max cF pi_form_sum)) 11 →
      (g.β * sc.T) ^ k ≤ (g.β * sc.T) ^ max (max (max c₁ nat_matrix_to_real) (max cF pi_form_sum)) 11 :=
    fun k hk => pow_le_pow_right₀ beta_in_t hk
  have cramer_rule_det : (1 : ℝ) ≤ ((max C₁ 1 : ℕ) : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast le_max_right C₁ 1)
  have h_root_exists_2 : ∀ k, k ≤ max (max (max c₁ nat_matrix_to_real) (max cF pi_form_sum)) 11 → sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ q' := by
    intro k hk
    have h_coeff_eq_5 : sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤
        sc.Y ^ sc.n * (g.β * sc.T) ^ max (max (max c₁ nat_matrix_to_real) (max cF pi_form_sum)) 11 :=
      mul_le_mul_of_nonneg_left (h_bound_for_k k hk) hY
    have h2' := le_mul_of_one_le_left
      (mul_nonneg hY (pow_nonneg (by linarith : (0 : ℝ) ≤ g.β * sc.T) (max (max (max c₁ nat_matrix_to_real) (max cF pi_form_sum)) 11))) cramer_rule_det
    rw [mul_assoc] at hq'
    linarith
  have h_log_inverse_eq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have root_le_t : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have log_q_le_t_2 : Real.log q' ≤ sc.T := by linarith
  have scaled_ten_pow_le_q : (q' : ℝ) * sc.T ^ 10 ≤ q := by
    have h3 : (1 : ℝ) ≤ 3 ^ r * (r + 1) := by
      have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := r)
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
    have q_ne_zero_6 : (0 : ℝ) ≤ q' * sc.T ^ 10 := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg valuation_subring_integral.le _)
    calc (q' : ℝ) * sc.T ^ 10 = (q' * sc.T ^ 10) * 1 := by ring
      _ ≤ (q' * sc.T ^ 10) * (3 ^ r * (r + 1)) := mul_le_mul_of_nonneg_left h3 q_ne_zero_6
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := h_eq_q
  have hf_le : ∀ i, (fun i => if i ∈ U then n' else 0) i ≤ sc.n := by
    intro i
    dsimp only
    split_ifs <;> omega
  have nonzero_support : ∀ i, (fun i => if i ∈ U then n' else 0) i ≠ 0 →
      i < g.K ∧ g.pairing_map i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) := by
    intro i hi
    dsimp only at hi
    by_cases h : i ∈ U
    · exact hU i h
    · simp [h] at hi
  have hst : ∀ l : ℕ, decreasing_truncated_sequence_prop sc.n (scaled_weighted_indicator_sum g (fun i => if i ∈ U then n' else 0) r l) :=
    fun l => sieve_weight_fiber_structure.property_upward_closed (sieve_weight_fiber_structure.weight_satisfies_property g U n' r l) hu_2
  have hle : ∀ l : ℕ, ∀ j μ, scaled_weighted_indicator_sum g (fun i => if i ∈ U then n' else 0) r l j μ ≤ 1 :=
    fun l => sieve_weight_fiber_structure.upper_bound_one_sieve_weight_fiber_structure g _ hr1 l
  have hon : ∀ l : ℕ, g.consistent_weighting (scaled_weighted_indicator_sum g (fun i => if i ∈ U then n' else 0) r l) :=
    fun l => sieve_weight_fiber_structure.weight_satisfies_g_property g _ r l
  have term_dkpmwk : g.β⁻¹ ≤ sc.τ := sieve_card_bound.1.2
  have h_aeval_eq_map : integral_section_main cF sc g sc.T := sieve_weight_fiber_structure.downward_closing (by omega) snd_2
  have h_option_equiv_eq : (g.β * sc.T) ^ cF ≤ sc.G := (h_bound_for_k cF (by omega)).trans hG
  have h_approx_field : ∀ l : Fin (r + 1), w.field_sieve_data sc q' (scaled_weighted_indicator_sum g (fun i => if i ∈ U then n' else 0) r l) := fun l =>
    (h_main_hypothesis_4 w sc g h_aeval_eq_map h_option_equiv_eq he term_dkpmwk _ q' (hst l) (hon l) (hle l) (h_root_exists_2 cF (by omega)) log_q_le_t_2).some
  have h_fin_r : ∀ l : Fin (r + 1),
      w.field_sieve_data sc q' (fun j μ => scaled_weighted_indicator_sum g (fun i => if i ∈ U then n' else 0) r l j μ - 1 / 2) := fun l =>
    (h_main_hypothesis_4 w sc g h_aeval_eq_map h_option_equiv_eq he term_dkpmwk _ q' (sieve_weight_fiber_structure.subtraction_preserves_property _ (hst l)) (sieve_weight_fiber_structure.g_property_subtraction_invariant _ (hon l))
      (fun j μ => tsub_le_self.trans (hle l j μ)) (h_root_exists_2 cF (by omega)) log_q_le_t_2).some
  have hi₀' : ⌈(C₁ : ℝ) * Real.log Θ / g.η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    have hl : 0 ≤ Real.log Θ := Real.log_nonneg h_defect_lower_bound
    have hC : (C₁ : ℝ) ≤ ((max C₁ 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left C₁ 1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hl) g.h_eta_pos_4.le
  have h_le_trans : (C₁ : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c₁ ≤ q' := by
    have hC : (C₁ : ℝ) ^ r ≤ ((max C₁ 1 : ℕ) : ℝ) ^ r :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le_max_left C₁ 1) r
    have hb : 0 ≤ (g.β * sc.T) ^ c₁ := pow_nonneg (by linarith) _
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hC hY) (h_bound_for_k c₁ (by omega)) hb
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hY)).trans hq'
  have hA := h1 w sc g (sieve_weight_fiber_structure.antitone_in_c_sieve_weight_fiber_structure_3 (by omega) sieve_card_bound) (sieve_weight_fiber_structure.downward_closing (by omega) snd_2)
    ((h_bound_for_k c₁ (by omega)).trans hG) h_omega_tends_zero ((pow_le_pow_right₀ wronskian_valuation_bounds_2 (by omega)).trans h_pow_le_17) he Θ r hr1 hrn r_le_theta hΘ
    ((pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans h_scaled_bound_le_threshold) h_sep h_valuation_bound_14 hη ϖ i₀ hi₀' hK hϖ
    (fun i => if i ∈ U then n' else 0) hf_le nonzero_support R hR1 valuation_compat q q' h_eq_q nonvanishing_log_representation h_le_trans J h_approx_field
  have h_degree_bound_22 := matrix_word_data.corner_distance_structure.scale_tower (5 * r : ℝ≥0) hA
  have hB := sieve_weight_fiber_structure.smul_pair_proportional (w := w) (10 * r : ℝ≥0) (1 / 2)
    (approximation_data_field_sieve_construction.iInf_mem_x fun α : Unit × Fin (r + 1) => (h_approx_field α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
  rw [show (10 * r : ℝ≥0) * (1 / 2) = 5 * r by apply NNReal.eq; push_cast; ring] at hB
  have h_remainder_11 : main_hypothesis_bundle_main_sieve_estimate dioph_approx sc g := sieve_weight_fiber_structure.antitone_in_c_sieve_weight_fiber_structure_3 (by omega) sieve_card_bound
  have h_partial_choice : integral_section_main nat_matrix_to_real sc g sc.T := sieve_weight_fiber_structure.downward_closing (by omega) snd_2
  have all_evals_vanish_3 : (g.β * sc.T) ^ nat_matrix_to_real ≤ sc.G := (h_bound_for_k nat_matrix_to_real (by omega)).trans hG
  have height_bound_bilinear : ∀ l : Fin (r + 1),
      matrix_word_data.corner_distance_structure (matrix_word_data.scale_tower (1 / 2) (h_approx_field l).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (h_fin_r l).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction (zmod_equidistribution_main.sieve_decay_power sc 4) := fun l =>
    h_transform_set w sc g h_remainder_11 h_partial_choice all_evals_vanish_3 h_omega_tends_zero he _ n' hu_2 (sieve_weight_fiber_structure.weight_satisfies_property g U n' r l) (hle l) (hon l) i₀ _
      (sieve_weight_fiber_structure.ceil_log_8_5_le_K g hK) (sieve_weight_fiber_structure.exp_ceil_log_over_eta_bound g sc.sc_T_lower_bound) (sieve_weight_fiber_structure.nonzero_support_localization g U n' r l i₀ ϖ hϖ hU)
      q q' norm_inv_two_rat_le_one scaled_ten_pow_le_q nonvanishing_log_representation (h_root_exists_2 nat_matrix_to_real (by omega)) (h_approx_field l) (h_fin_r l)
  have h_kronecker : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := Real.rpow_nonneg valuation_subring_integral.le _
  have hC := weighted_integral_sum_proximity.shifted_product_proximity (θ := 1 / 2) h_kronecker (fun α : Unit × Fin (r + 1) => h_approx_field α.2)
    (fun α => h_fin_r α.2) (fun α => height_bound_bilinear α.2)
  have hC' := matrix_word_data.corner_distance_structure.smul (10 * r : ℝ≥0) hC
  have exists_orthogonal_nilpotent_element : ∀ l : Fin (r + 1), weighted_indicator_sum_sieve_approximation_3 g U r l =
      (10 : ℝ≥0) • (fun j μ => scaled_weighted_indicator_sum g (fun i => if i ∈ U then n' else 0) r l j μ - 1 / 2) := by
    intro l
    rw [sieve_weight_fiber_structure.minus_one_half_equals_scaled g U hr1 h_finrank_sum l, smul_smul]
    norm_num
  have hD := weighted_integral_sum_proximity.smul_pair_proximity (10 : ℝ≥0) (fun α : Unit × Fin (r + 1) => h_fin_r α.2)
    (fun α => cast (congrArg (fun b => w.field_sieve_data sc q' b) (exists_orthogonal_nilpotent_element α.2)) (J' α.2))
  have hD' := matrix_word_data.corner_distance_structure.smul (r : ℝ≥0) hD
  have h_sub_prod : (approximation_data_field_sieve_construction.iInf_mem_x fun α : Unit × Fin (r + 1) =>
      (cast (congrArg (fun b => w.field_sieve_data sc q' b) (exists_orthogonal_nilpotent_element α.2)) (J' α.2)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) =
      approximation_data_field_sieve_construction.iInf_mem_x fun α : Unit × Fin (r + 1) => (J' α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction := by
    congr 1
    funext α
    exact cast_congruence_preserves_component (exists_orthogonal_nilpotent_element α.2) (J' α.2)
  intro X hX
  have e1 := h_degree_bound_22 X hX
  have e2 := hB X hX
  have eval_rename_sum_inr_eq_aeval_map := hC' X hX
  have bounded_rational_projection_from_linear_map := hD' X hX
  rw [h_sub_prod] at bounded_rational_projection_from_linear_map
  have hd : (approximation_data_field_sieve_construction.smul (10 * r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α : Unit × Fin (r + 1) => (h_fin_r α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X =
      (approximation_data_field_sieve_construction.smul (r : ℝ≥0) (approximation_data_field_sieve_construction.smul 10 (approximation_data_field_sieve_construction.iInf_mem_x fun α : Unit × Fin (r + 1) => (h_fin_r α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))).Y X := by
    show (10 * r : ℝ≥0) • _ = (r : ℝ≥0) • (10 : ℝ≥0) • _
    rw [smul_smul, mul_comm]
  rw [← hd] at bounded_rational_projection_from_linear_map
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = ((r + 1 : ℕ) : ℝ) := by simp
  rw [hcard] at eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map
  have h_k_exists_2 := hE sc ce (by omega) he Θ r r_le_theta hΘ ((pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans h_scaled_bound_le_threshold)
  have distance_triangle_ineq := dist_triangle4 ((matrix_word_data.scale_tower (5 * r : ℝ≥0) (construct_from_J r 0 J q' ϖ R)).Y X)
    ((matrix_word_data.scale_tower (5 * r : ℝ≥0) (approximation_data_field_sieve_construction.smul (10 * r : ℝ≥0)
      (approximation_data_field_sieve_construction.iInf_mem_x fun α : Unit × Fin (r + 1) => (h_approx_field α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))).Y X)
    ((approximation_data_field_sieve_construction.smul (10 * r : ℝ≥0) (matrix_word_data.scale_tower (1 / 2)
      (approximation_data_field_sieve_construction.iInf_mem_x fun α : Unit × Fin (r + 1) => (h_approx_field α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))).Y X)
    ((approximation_data_field_sieve_construction.smul (10 * r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α : Unit × Fin (r + 1) => (h_fin_r α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X)
  have h_upper_tri_inv := dist_triangle ((matrix_word_data.scale_tower (5 * r : ℝ≥0) (construct_from_J r 0 J q' ϖ R)).Y X)
    ((approximation_data_field_sieve_construction.smul (10 * r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α : Unit × Fin (r + 1) => (h_fin_r α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X)
    ((approximation_data_field_sieve_construction.smul (r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α : Unit × Fin (r + 1) => (J' α.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X)
  linarith

end spectral_character_approximation.normalization_structure.galois_compositum_lift
