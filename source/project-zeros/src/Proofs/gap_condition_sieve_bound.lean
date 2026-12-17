module
public import Proofs.inductive_sieve_growth
public import Proofs.iterative_approximation
public import Proofs.modulus_transport_sieve
public import Proofs.lwe_approximation_transfer
public import Proofs.admissible_function_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.subexponential_matrix
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair
open spectral_character_approximation.subexponential_matrix.mixed_log_approximation_transfer

structure main_hypothesis_bundle_gap_condition_sieve_construction (c : ℕ) (Θ : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] (f : Λ → ℤ → ℕ) (θ : ℝ≥0) {k : ℕ} (ν : Fin k → ℤ) (Hn J ϖ lam : ℝ) (t : ℝ≥0)
    (lo U zc z S₀ S₁ radius_val h_lo_eq_a h_embedding_eq_2 decomp_proximity h_weight_bound_13 h_decomp_proximity : ℝ) : Prop where
  ne : Nonempty Λ
  env : filter_condition_structure c Θ sc h η (Fintype.card (Λ × Fin (m + 1)))
  t_lower_bound : sc.T ^ c ≤ (t : ℝ)
  theorem_sieve_with_prime_q0 : zeta_root_condition w sc h η m 0 (log_threshold_exponent η) lo (U + 30 * Real.log sc.T) zc
  shift_join : parameter_conditions η f
  f_eval_valuation_le_one : ∀ ℓ k, f ℓ k ≤ m
  ratio : Real.exp (log_threshold_exponent η * η) ≤ 1.9
  h_theta_bound_11 : 2 * h / lam ≤ θ
  theta_norm_bound_smooth_fiber_analysis : θ ≤ 1 / 8
  cur_k_pow_60_le_T : 3 ≤ k
  tail_span_le_full_span : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  inj : Function.Injective ν
  nodes : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn
  log_hn_bound_2 : Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ)
  good_regime_t_positive : 0 < t
  log_sum_expansion : lam = k * (t : ℝ)
  group_order_times_T_power_bound : 16 * h ≤ lam
  neighborhood_ordering_transitivity : (t : ℝ) ≤ h
  U36_one_plus_U_bound : 4 ≤ J
  j_filtration_decreasing : J ≤ sc.T
  quadratic_form_eq : ϖ ^ 2 = 10 * Real.log J / J
  weight_nonneg_x : 0 ≤ ϖ
  gap_bound_2 : k * Θ ^ c * ϖ ≤ 1
  m_le_n : m ≤ sc.n
  zc_nonneg : 0 ≤ zc
  n_lq_plus_cw_le_3nY : zc ≤ lo
  floor : zc + c * Real.log sc.T + Real.log 2 ≤ h_lo_eq_a * Real.log 2
  h_log_bound_161 : (m + 1) * Real.log 5 + c * Real.log sc.T ≤ h_lo_eq_a * Real.log 2
  ceil : h_embedding_eq_2 * Real.log 2 ≤ z
  h_z_lower_bound : 1 ≤ z
  kappa_z_bound : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ)
  m_leq_D_n : (m : ℝ) ≤ Θ
  h_z_le_theta : z ≤ Θ
  h_log_bound_148 : Real.log (2 * Hn) ≤ Θ
  rat : matrix_word_data.parameter_constraints_predicate_height_bounds S₀ S₁ radius_val
  h_lower_bound_35 : radius_val ≤ sc.T⁻¹
  h_sieve_bound_12 : decomp_proximity ≤ S₁ / 2
  h_gap_condition_2 : decomp_proximity + 6 ≤ sc.G ^ 5
  gap_bound : decomp_proximity / Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ
  card_times_z_le_s1 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁
  log_bound_38 : Real.log S₁ ≤ Θ
  h_gap_bound : h_weight_bound_13 ≤ sc.T ^ (-(1 / 2 : ℝ))
  gap_le_one : h_decomp_proximity ≤ 1
  lo_le : lo ≤ 3 * Θ
  upper_monotone_in_level : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)

def error_bound_expression_gap_condition_sieve_construction (c : ℕ) (sc : sieve_parameter_context) (h η : ℝ) (M k : ℕ) (Θ lam ε ϖ : ℝ) (t : ℝ≥0) (S₀ S₁ : ℝ) : ℝ :=
  M * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
    (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) + 200 * S₁ ^ 6 * Real.log S₀

set_option maxHeartbeats 800000 in
theorem main_existence_theorem_gap_condition_sieve_construction (hH : additive_combinatorics_sieve.uniform_nonempty_property) (hL : iterative_approximation_step_admissible_function_sieve hH) : ∃ c : ℕ, ∀ {Θ : ℝ} {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {Λ : Type}
    [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ} {θ : ℝ≥0} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    {lo U zc z S₀ S₁ radius_val h_lo_eq_a h_embedding_eq_2 decomp_proximity h_weight_bound_13 h_decomp_proximity : ℝ},
    main_hypothesis_bundle_gap_condition_sieve_construction c Θ w sc h η m f θ ν Hn J ϖ lam t lo U zc z S₀ S₁ radius_val h_lo_eq_a h_embedding_eq_2 decomp_proximity h_weight_bound_13 h_decomp_proximity →
    inductive_step_with_growth w sc h η m f θ Hn J h_lo_eq_a h_embedding_eq_2 lo U (S₀ / 10 ^ 10) decomp_proximity h_weight_bound_13 h_decomp_proximity
      (error_bound_expression_gap_condition_sieve_construction c sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam h_decomp_proximity ϖ t S₀ S₁)
      (2000 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁) (100 * radius_val + 30 / t)
      (Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) (Real.log Hn + 50 * Real.log sc.T)
      (100 * h_weight_bound_13 + 5 * o₁ sc + 100 / t + Θ * Real.sqrt η) (Real.log Hn + (70 + c) * Real.log sc.T + 20 * Θ) := by
  obtain ⟨c, hc⟩ := hL
  refine ⟨c + 1, ?_⟩
  intro Θ w sc h η m Λ _ _ f θ k ν Hn J ϖ lam t lo U zc z S₀ S₁ radius_val h_lo_eq_a h_embedding_eq_2 decomp_proximity h_weight_bound_13 h_decomp_proximity beta_T_bounds
  intro s e A D R o ε Uc hs transcendence_linear_dependence_from_unique_derivation sieve_nonzero_cond function_space_pullback hA1 hA2 hD irreducible_component_char hR ho ho' hε hε' hUc sieve_card_bound st
  haveI := beta_T_bounds.ne
  have env := beta_T_bounds.env
  have hη : 0 < η := env.h_eta_pos_4
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) env.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have eval_sum_result : (2 : ℝ) ≤ 10 ^ 5000 :=
    le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0))
  have iterated_tower_bounds_2 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (le_trans eval_sum_result env.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1)
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) beta_T_bounds.rat.h_height_lower_bound_2
  have hδr : 0 ≤ radius_val := le_trans (one_div_nonneg.mpr hS₁) beta_T_bounds.rat.delta_lower_bound
  have log_s1_nonneg_2 : 0 ≤ Real.log S₁ := Real.log_nonneg (le_trans (by norm_num) beta_T_bounds.rat.h_height_lower_bound_2)
  have hΘ : 1 ≤ Θ := le_trans beta_T_bounds.h_z_lower_bound beta_T_bounds.h_z_le_theta
  have ht : (0 : ℝ) < t := NNReal.coe_pos.mpr beta_T_bounds.good_regime_t_positive
  have hh : 0 < h := lt_of_lt_of_le ht beta_T_bounds.neighborhood_ordering_transitivity
  have is_homogeneous : 0 ≤ lam := by linarith [beta_T_bounds.group_order_times_T_power_bound]
  have h_case : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg c) h_log_abs_norm
  have house_pow_le_pow_house : Θ ^ c ≤ Θ ^ (c + 1) := pow_le_pow_right₀ hΘ (Nat.le_succ c)
  have h_valid_pair : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hη.le _
  have hY : 0 ≤ Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) :=
    add_nonneg (add_nonneg (Real.sqrt_nonneg ϖ) h_valid_pair) (Real.sqrt_nonneg _)
  have term_odirzr : 0 ≤ Real.log Hn := by
    have boolean_component_weight := beta_T_bounds.nodes ⟨0, by have := beta_T_bounds.cur_k_pow_60_le_T; omega⟩
    have h1 : (1 : ℝ) ≤ (ν ⟨0, by have := beta_T_bounds.cur_k_pow_60_le_T; omega⟩ : ℝ) := by exact_mod_cast boolean_component_weight.1
    exact Real.log_nonneg (le_trans h1 boolean_component_weight.2)
  have hfl := beta_T_bounds.floor
  have h_pair_bounds := beta_T_bounds.h_log_bound_161
  have mono_estimates := sieve_card_bound
  push_cast at hfl h_pair_bounds mono_estimates
  have hm : ∀ α : Λ × Fin (m + 1), h_lo_eq_a ≤ (e α.2 : ℝ) ∧ (e α.2 : ℝ) + 1 ≤ h_embedding_eq_2 := fun α =>
    function_space_pullback α.2 (Nat.lt_succ_iff.mp α.2.isLt)
  have hb : ∀ α : Λ × Fin (m + 1), h_lo_eq_a * Real.log 2 ≤ e α.2 * Real.log 2 ∧
      e α.2 * Real.log 2 + Real.log 2 ≤ h_embedding_eq_2 * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hm α).1 linear_le_tower.le, by
      have := mul_le_mul_of_nonneg_right (hm α).2 linear_le_tower.le
      linarith⟩
  have hlm : ∀ α : Λ × Fin (m + 1), h_lo_eq_a - 1 ≤ (shift_exponents_at_s e s α.2 : ℝ) ∧ (shift_exponents_at_s e s α.2 : ℝ) ≤ h_embedding_eq_2 := by
    intro α
    have hα := hm α
    unfold shift_exponents_at_s
    simp only [Function.update_apply]
    split_ifs with h1 h2
    · rw [h1] at hα
      push_cast [Nat.cast_sub transcendence_linear_dependence_from_unique_derivation]
      constructor <;> linarith [hα.1, hα.2]
    · have h3 := function_space_pullback (s + 1) (by omega)
      push_cast
      exact ⟨by linarith only [h3.1, h3.2], by linarith only [h3.1, h3.2]⟩
    · exact ⟨by linarith only [hα.1, hα.2], by linarith only [hα.1, hα.2]⟩
  have hba : ∀ α : Λ × Fin (m + 1), (h_lo_eq_a - 1) * Real.log 2 ≤ shift_exponents_at_s e s α.2 * Real.log 2 ∧
      shift_exponents_at_s e s α.2 * Real.log 2 ≤ h_embedding_eq_2 * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hlm α).1 linear_le_tower.le, mul_le_mul_of_nonneg_right (hlm α).2 linear_le_tower.le⟩
  obtain ⟨h_good_regime, hqa⟩ := equiv_preserves_weighted_structure (Λ := Λ) s hs transcendence_linear_dependence_from_unique_derivation
  haveI : ∀ α, NeZero ((punctured_index_equiv m s hs Λ).rescale_modulus 2 (power_of_two_from_index m e) α) := fun α => by
    rw [hqa]
    infer_instance
  have hlq : ∀ α : Λ × Fin (m + 1), Real.log ((power_of_two_from_index m e α : ℕ) : ℝ) = e α.2 * Real.log 2 := fun α =>
    log_two_pow _
  have log_semiconj_map : ∀ α : Λ × Fin (m + 1), Real.log (((punctured_index_equiv m s hs Λ).rescale_modulus 2 (power_of_two_from_index m e) α : ℕ) : ℝ) =
      shift_exponents_at_s e s α.2 * Real.log 2 := fun α => by
    rw [hqa]
    exact log_two_pow _
  have hA : (A : ℝ) ≤ 1 := by exact_mod_cast hA2
  have valuation_quadratic_bounds : hypotheses sc h η m 0 (log_threshold_exponent η) (punctured_index_equiv m s hs Λ) (shifted_frequency_function m f) A (power_of_two_from_index m e) 2 ν Hn J ϖ lam t :=
    { main_hypothesis_implies_conclusion_main_hypothesis_bundle := env.main_hypothesis_implies_conclusion_main_hypothesis_bundle
      h_eta_pos_4 := hη
      bound_A_jR_ge_R := by
        rw [← NNReal.coe_le_coe]
        have : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
        rw [this]
        linarith [NNReal.coe_nonneg θ]
      ack_bound_by_iterate_bounded_complex_field_properties := hA2
      f_eval_valuation_le_one := fun α j => by
        unfold shifted_frequency_function
        have := beta_T_bounds.f_eval_valuation_le_one α.1 j
        omega
      m_leq_D_n := beta_T_bounds.m_le_n
      span_abbrev := fun π j => equiv_function_transfer s hs f π j
      ok := fun α => holds_mixed_log_approximation_transfer hη hA2 beta_T_bounds.shift_join beta_T_bounds.f_eval_valuation_le_one α
      k0_nonneg_2 := le_refl 0
      ratio := beta_T_bounds.ratio
      field_holds_lipschitz_homomorphism_fiber_function := h_good_regime
      pow_two_is_primrec := fun α => ⟨e α.2, rfl⟩
      a_prime_bound := le_refl 2
      cur_k_pow_60_le_T := beta_T_bounds.cur_k_pow_60_le_T
      tail_span_le_full_span := beta_T_bounds.tail_span_le_full_span
      inj := beta_T_bounds.inj
      nodes := beta_T_bounds.nodes
      log_hn_bound_2 := beta_T_bounds.log_hn_bound_2
      good_regime_t_positive := beta_T_bounds.good_regime_t_positive
      log_sum_expansion := beta_T_bounds.log_sum_expansion
      group_order_times_T_power_bound := beta_T_bounds.group_order_times_T_power_bound
      neighborhood_ordering_transitivity := beta_T_bounds.neighborhood_ordering_transitivity
      distance_p1X_2L := fun π => by
        obtain ⟨hu, hl⟩ := equiv_up_lo_maps (Λ := Λ) s hs π
        rw [hu, hl]
        simpa [power_of_two_from_index] using sieve_nonzero_cond
      U36_one_plus_U_bound := beta_T_bounds.U36_one_plus_U_bound
      j_filtration_decreasing := beta_T_bounds.j_filtration_decreasing
      weight_nonneg_x := beta_T_bounds.weight_nonneg_x
      quadratic_form_eq := beta_T_bounds.quadratic_form_eq }
  have h_last_bound_3 : 0 ≤ weighted_entropy_sum_gap_condition_sieve_construction η m f s := Finset.sum_nonneg fun ℓ _ => weight_nonneg_counting_estimate_sieve _ hη _ _ _
  have l_ne_one : 0 ≤ weighted_entropy_sum_gap_condition_sieve_construction η m f (s + 1) := Finset.sum_nonneg fun ℓ _ => weight_nonneg_counting_estimate_sieve _ hη _ _ _
  have hsum : (∑ π : Λ, ((grid_function_type.exists_J_prime_halved (shifted_frequency_function m f ((punctured_index_equiv m s hs Λ).up π))).wt η m 0 (log_threshold_exponent η) -
      (grid_function_type.exists_J_prime_halved (shifted_frequency_function m f ((punctured_index_equiv m s hs Λ).lo π))).wt η m 0 (log_threshold_exponent η))) =
      weighted_entropy_sum_gap_condition_sieve_construction η m f (s + 1) - weighted_entropy_sum_gap_condition_sieve_construction η m f s := by
    unfold weighted_entropy_sum_gap_condition_sieve_construction
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    obtain ⟨hu, hl⟩ := equiv_up_lo_maps (Λ := Λ) s hs ℓ
    rw [hu, hl]
    rfl
  have hX : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t +
        Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) ≤
      (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ (c + 1) * (lam * (h_decomp_proximity + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t +
        Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) := by
    have hr : 0 ≤ (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) :=
      mul_nonneg (by linarith only [is_homogeneous, hh]) (Real.rpow_nonneg (by linarith only [analytic_approx]) _)
    have hx0 : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
        (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by
      have := mul_nonneg is_homogeneous (add_nonneg (add_nonneg (add_nonneg hε (Real.sqrt_nonneg ϖ)) h_valid_pair) (Real.sqrt_nonneg (o₁ sc)))
      have := Real.sqrt_nonneg (k * lam * h * ϖ)
      linarith
    have valuation_ring_hom_prop : lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) ≤ lam * (h_decomp_proximity + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
      mul_le_mul_of_nonneg_left (by linarith) is_homogeneous
    have hc0 : (0 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := Nat.cast_nonneg _
    exact mul_le_mul (mul_le_mul_of_nonneg_left house_pow_le_pow_house hc0) (by linarith) hx0
      (mul_nonneg hc0 (le_trans (pow_nonneg (by linarith) _) house_pow_le_pow_house))
  have h_obtain_mid : D + energy_estimate_expression sc h η m 0 (log_threshold_exponent η) (punctured_index_equiv m s hs Λ) (shifted_frequency_function m f) A 2 k c Θ lam ε ϖ t +
        200 * S₁ ^ 6 * Real.log S₀ ≤
      D + A * h * (weighted_entropy_sum_gap_condition_sieve_construction η m f (s + 1) - weighted_entropy_sum_gap_condition_sieve_construction η m f s) * Real.log 2 +
        error_bound_expression_gap_condition_sieve_construction (c + 1) sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam h_decomp_proximity ϖ t S₀ S₁ := by
    unfold energy_estimate_expression error_bound_expression_gap_condition_sieve_construction
    rw [hsum]
    push_cast
    linarith [hX]
  have prod_in_weight_submodule : (A : ℝ) * h * (weighted_entropy_sum_gap_condition_sieve_construction η m f (s + 1) - weighted_entropy_sum_gap_condition_sieve_construction η m f s) * Real.log 2 ≤
      h * weighted_entropy_sum_gap_condition_sieve_construction η m f (s + 1) * Real.log 2 := by
    have last_witness : (A : ℝ) * (weighted_entropy_sum_gap_condition_sieve_construction η m f (s + 1) - weighted_entropy_sum_gap_condition_sieve_construction η m f s) ≤ weighted_entropy_sum_gap_condition_sieve_construction η m f (s + 1) := by
      nlinarith [mul_nonneg (NNReal.coe_nonneg A) h_last_bound_3, mul_le_mul_of_nonneg_right hA l_ne_one]
    have := mul_le_mul_of_nonneg_left last_witness (mul_nonneg hh.le linear_le_tower.le)
    nlinarith [this]
  have h_matrix_eq : R ≤ decomp_proximity := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2000) (Real.sqrt_nonneg
      ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * z))) log_s1_nonneg_2
    linarith
  have h_poly_eval_zero_2 : R / Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ :=
    le_trans (div_le_div_of_nonneg_right h_matrix_eq (Real.sqrt_nonneg _)) beta_T_bounds.gap_bound
  have hto : 0 ≤ 30 / (t : ℝ) := div_nonneg (by norm_num) ht.le
  have h7 : ∀ α : Λ × Fin (m + 1), zc + c * Real.log sc.T + Real.log 2 ≤ Real.log ((power_of_two_from_index m e α : ℕ) : ℝ) :=
    fun α => by rw [hlq α]; linarith [(hb α).1]
  have z_sub_x_ne_zero : ∀ α : Λ × Fin (m + 1), Real.log ((power_of_two_from_index m e α : ℕ) : ℝ) ≤ z :=
    fun α => by rw [hlq α]; linarith [(hb α).2, beta_T_bounds.ceil]
  have h_sub_ne_zero : ∀ α : Λ × Fin (m + 1), Real.log (((punctured_index_equiv m s hs Λ).rescale_modulus 2 (power_of_two_from_index m e) α : ℕ) : ℝ) ≤ z :=
    fun α => by rw [log_semiconj_map α]; linarith [(hba α).2, beta_T_bounds.ceil]
  have h21 : D + energy_estimate_expression sc h η m 0 (log_threshold_exponent η) (punctured_index_equiv m s hs Λ) (shifted_frequency_function m f) A 2 k c Θ lam ε ϖ t +
      200 * S₁ ^ 6 * Real.log S₀ ≤ S₀ / 10 ^ 10 := by linarith [h_obtain_mid, irreducible_component_char, prod_in_weight_submodule]
  have h_pos_anti : ∀ α : Λ × Fin (m + 1), Real.log ((power_of_two_from_index m e α : ℕ) : ℝ) + Real.log Hn + 70 * Real.log sc.T ≤ Uc :=
    fun α => by rw [hlq α]; linarith [(hb α).2]
  have h_exp_lower_bound_2 : lo + (c + 60) * Real.log sc.T + Real.log Hn ≤ Uc := by
    have h0 := function_space_pullback 0 (Nat.zero_le m)
    have he0 : (0 : ℝ) ≤ e 0 := Nat.cast_nonneg _
    have := mul_nonneg (show (0 : ℝ) ≤ h_embedding_eq_2 by linarith [h0.2]) linear_le_tower.le
    linarith [beta_T_bounds.lo_le]
  have h32 : (k : ℝ) * Θ ^ c * ϖ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left house_pow_le_pow_house (Nat.cast_nonneg k))
      beta_T_bounds.weight_nonneg_x) beta_T_bounds.gap_bound_2
  have h_inter_prop : ∀ α : Λ × Fin (m + 1), ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log ((power_of_two_from_index m e α : ℕ) : ℝ) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤
        Real.log (((punctured_index_equiv m s hs Λ).rescale_modulus 2 (power_of_two_from_index m e) α : ℕ) : ℝ) :=
    fun α => ⟨by rw [hlq α]; linarith [(hb α).1], by rw [log_semiconj_map α]; linarith [(hba α).1]⟩
  have h_iterate_product_bound_2 : ∀ α : Λ × Fin (m + 1), 20 * Θ + c * Real.log sc.T ≤ Uc - Real.log ((power_of_two_from_index m e α : ℕ) : ℝ) - Real.log Hn :=
    fun α => by rw [hlq α]; linarith [(hb α).2]
  have hsup : zeta_root_condition w sc h η m 0 (log_threshold_exponent η) lo (Uc + 30 * Real.log sc.T) zc := zeta_root_condition.mono (by linarith) beta_T_bounds.theorem_sieve_with_prime_q0
  have htc : sc.T ^ c ≤ (t : ℝ) := le_trans (pow_le_pow_right₀ analytic_approx (Nat.le_succ c)) beta_T_bounds.t_lower_bound
  have special_elem_exists : filter_condition_structure c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) := filter_condition_structure.mono (Nat.le_succ c) env
  obtain ⟨wi, R', q'', _, -, s', -, h_valuation_iff⟩ := hc valuation_quadratic_bounds special_elem_exists htc hsup beta_T_bounds.h_theta_bound_11 beta_T_bounds.theta_norm_bound_smooth_fiber_analysis beta_T_bounds.zc_nonneg h7 z_sub_x_ne_zero h_sub_ne_zero
    beta_T_bounds.h_z_lower_bound beta_T_bounds.kappa_z_bound beta_T_bounds.m_leq_D_n beta_T_bounds.h_z_le_theta h_poly_eval_zero_2 beta_T_bounds.h_log_bound_148 beta_T_bounds.rat beta_T_bounds.h_lower_bound_35
    (by linarith [beta_T_bounds.h_sieve_bound_12]) beta_T_bounds.card_times_z_le_s1 hD h21 ho (by linarith [beta_T_bounds.h_gap_bound]) hε
    (le_trans hε' beta_T_bounds.gap_le_one) h_pos_anti h_exp_lower_bound_2 beta_T_bounds.n_lq_plus_cw_le_3nY (by linarith [beta_T_bounds.upper_monotone_in_level]) (by linarith [beta_T_bounds.h_gap_condition_2]) beta_T_bounds.log_bound_38
    Fintype.card_pos h32 h_inter_prop beta_T_bounds.lo_le h_iterate_product_bound_2 st
  obtain ⟨s₂, hs₂⟩ := approximation_data_admissible_function_sieve.mono
    (D' := D + A * h * (weighted_entropy_sum_gap_condition_sieve_construction η m f (s + 1) - weighted_entropy_sum_gap_condition_sieve_construction η m f s) * Real.log 2 +
      error_bound_expression_gap_condition_sieve_construction (c + 1) sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam h_decomp_proximity ϖ t S₀ S₁)
    (R' := R + 2000 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁)
    (o' := o + (100 * radius_val + 30 / t))
    (ε' := ε + (Θ ^ (c + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc)) h_obtain_mid le_rfl (by linarith)
    (by nlinarith [mul_le_mul_of_nonneg_right house_pow_le_pow_house hY]) s'
  obtain ⟨s₃, hs₃⟩ := transfer_along_eq hqa s₂ (approx_bound_fn h η (scale_predicate (A - 2 * θ) (wrapped_shifted_frequency_grid m f)))
  refine ⟨s₃, fun δ hδ => hs₃ _ _ _ ?_⟩
  rw [hs₂]
  exact mono_in_U_delta (by linarith) (by linarith [beta_T_bounds.h_gap_bound]) (h_valuation_iff δ hδ)

structure simplified_hypothesis_bundle (c : ℕ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (lo U zc z S₀ S₁ radius_val h_lo_eq_a h_embedding_eq_2 decomp_proximity : ℝ) : Prop where
  h_eta_pos_4 : 0 < η
  lo_nonneg : 0 ≤ lo
  n_lq_plus_cw_le_3nY : zc ≤ lo
  main_hypothesis_implies_conclusion_main_hypothesis_bundle : zmod_equidistribution_main.sieve_condition sc
  linear_log_cubic_bound : sc.e ≤ (sc.T ^ c)⁻¹
  theorem_sieve_with_prime_q0 : zeta_root_condition w sc h η m 0 (log_threshold_exponent η) lo (U + 30 * Real.log sc.T) zc
  shift_join : parameter_conditions η f
  f_eval_valuation_le_one : ∀ ℓ k, f ℓ k ≤ m
  floor : zc ≤ h_lo_eq_a * Real.log 2
  ceil : h_embedding_eq_2 * Real.log 2 ≤ z
  h_z_lower_bound : 1 ≤ z
  kappa_z_bound : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ)
  rat : matrix_word_data.parameter_constraints_predicate_height_bounds S₀ S₁ radius_val
  h_sieve_bound_12 : decomp_proximity ≤ S₁ / 2
  card_times_z_le_s1 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁
  upper_monotone_in_level : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)

theorem main_existence_bound_gap_condition_sieve_construction : ∃ c : ℕ, ∀ {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {lo U zc z S₀ S₁ radius_val h_lo_eq_a h_embedding_eq_2 decomp_proximity h_weight_bound_13 : ℝ},
    simplified_hypothesis_bundle c w sc h η m f lo U zc z S₀ S₁ radius_val h_lo_eq_a h_embedding_eq_2 decomp_proximity →
    inductive_step_initial_update w sc h η m f h_lo_eq_a h_embedding_eq_2 lo U (S₀ / 10 ^ 10) decomp_proximity h_weight_bound_13 (S₁ ^ 6 * Real.log S₀) radius_val (2 * radius_val) (o₁ sc)
      (10 * Real.log sc.T) (o₁ sc) (lo + (c + 30) * Real.log sc.T) := by
  obtain ⟨c, hc⟩ := spectral_character_approximation.canonical_submodule_pair.main_existence_theorem_admissible_function_sieve_2
  refine ⟨c, ?_⟩
  intro w sc h η m Λ _ _ _ f lo U zc z S₀ S₁ radius_val h_lo_eq_a h_embedding_eq_2 decomp_proximity h_weight_bound_13 beta_T_bounds
  intro e₀ e A D R o ε Uc function_space_pullback he₀ hA hD irreducible_component_char hR ho ho' hUc sieve_card_bound st
  have hη : 0 < η := beta_T_bounds.h_eta_pos_4
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) beta_T_bounds.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_regulator_bound : 0 ≤ Real.log S₀ := Real.log_nonneg (le_trans (by norm_num) beta_T_bounds.rat.s_lower_bound_2)
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) beta_T_bounds.rat.h_height_lower_bound_2
  have hδr : 0 ≤ radius_val := le_trans (one_div_nonneg.mpr hS₁) beta_T_bounds.rat.delta_lower_bound
  have h_compact_covering : 0 ≤ S₁ ^ 6 * Real.log S₀ := mul_nonneg (pow_nonneg hS₁ 6) h_regulator_bound
  have h_case : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg c) h_log_abs_norm
  have hlo := beta_T_bounds.lo_nonneg
  have h_nonneg_41 : 0 ≤ h_embedding_eq_2 := by
    have h0 := function_space_pullback 0 (Nat.zero_le m)
    have : (0 : ℝ) ≤ e 0 := Nat.cast_nonneg _
    linarith [h0.2]
  have h_mul_nonneg : 0 ≤ h_embedding_eq_2 * Real.log 2 := mul_nonneg h_nonneg_41 linear_le_tower.le
  have lo_bound_2 : lo + (c + 30) * Real.log sc.T ≤ Uc := by linarith
  have hm : ∀ α : Λ × Fin (m + 1), h_lo_eq_a ≤ (e α.2 : ℝ) ∧ (e α.2 : ℝ) + 1 ≤ h_embedding_eq_2 := fun α =>
    function_space_pullback α.2 (Nat.lt_succ_iff.mp α.2.isLt)
  have hu : ∀ α : Λ × Fin (m + 1), h_lo_eq_a ≤ ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) ∧
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) + 1 ≤ h_embedding_eq_2 := by
    intro α
    rw [Function.update_apply]
    split_ifs
    · exact he₀
    · exact hm α
  have hb : ∀ α : Λ × Fin (m + 1), h_lo_eq_a * Real.log 2 ≤ e α.2 * Real.log 2 ∧
      e α.2 * Real.log 2 + Real.log 2 ≤ h_embedding_eq_2 * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hm α).1 linear_le_tower.le, by
      have := mul_le_mul_of_nonneg_right (hm α).2 linear_le_tower.le
      linarith⟩
  have hb₂ : ∀ α : Λ × Fin (m + 1), h_lo_eq_a * Real.log 2 ≤ ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ∧
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 + Real.log 2 ≤ h_embedding_eq_2 * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hu α).1 linear_le_tower.le, by
      have := mul_le_mul_of_nonneg_right (hu α).2 linear_le_tower.le
      linarith⟩
  have hlq : ∀ α : Λ × Fin (m + 1), Real.log ((power_of_two_from_index m e α : ℕ) : ℝ) = e α.2 * Real.log 2 := fun α =>
    log_two_pow _
  have h_log_le_2 : ∀ α : Λ × Fin (m + 1), Real.log ((power_of_two_from_index m (Function.update e 0 e₀) α : ℕ) : ℝ) =
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 := fun α => log_two_pow _
  have hq : conditional_modulus (scale_predicate A (wrapped_shifted_frequency_grid m f)) (power_of_two_from_index m e) (power_of_two_from_index m (Function.update e 0 e₀)) =
      power_of_two_from_index m (Function.update e 0 e₀) := by
    funext α
    unfold conditional_modulus
    split_ifs with hz
    · rfl
    · have h0 : (α.2 : ℕ) ≠ 0 := fun h0 => hz (at_zero_mixed_log_approximation_transfer beta_T_bounds.f_eval_valuation_le_one A α h0)
      simp only [power_of_two_from_index, Function.update_of_ne h0]
  haveI : ∀ α, NeZero (conditional_modulus (scale_predicate A (wrapped_shifted_frequency_grid m f)) (power_of_two_from_index m e) (power_of_two_from_index m (Function.update e 0 e₀)) α) :=
    fun α => by
      unfold conditional_modulus
      split_ifs <;> infer_instance
  obtain ⟨s', -, h_valuation_iff⟩ := hc (k₀ := 0) (k₁ := log_threshold_exponent η) (U := Uc) (S := S₀) (σ := Λ × Fin (m + 1))
    (P := scale_predicate A (wrapped_shifted_frequency_grid m f)) (q := power_of_two_from_index m e) (power_of_two_from_index m (Function.update e 0 e₀)) beta_T_bounds.main_hypothesis_implies_conclusion_main_hypothesis_bundle beta_T_bounds.linear_log_cubic_bound
    (zeta_root_condition.mono (by linarith) beta_T_bounds.theorem_sieve_with_prime_q0) (fun α => holds_mixed_log_approximation_transfer hη hA beta_T_bounds.shift_join beta_T_bounds.f_eval_valuation_le_one α)
    (fun α => by rw [hlq α]; linarith [(hb α).1, beta_T_bounds.floor])
    (fun α => by rw [hlq α]; linarith [(hb α).2, beta_T_bounds.ceil]) beta_T_bounds.h_z_lower_bound beta_T_bounds.kappa_z_bound beta_T_bounds.rat
    (by linarith [beta_T_bounds.h_sieve_bound_12]) beta_T_bounds.card_times_z_le_s1 (by linarith)
    (fun α => by rw [hlq α]; linarith [(hb α).2]) lo_bound_2 beta_T_bounds.n_lq_plus_cw_le_3nY (by linarith [beta_T_bounds.upper_monotone_in_level])
    (fun α => ⟨by rw [h_log_le_2 α]; linarith [(hb₂ α).1, beta_T_bounds.floor], by rw [h_log_le_2 α]; linarith [(hb₂ α).2, beta_T_bounds.ceil]⟩)
    (fun α => by rw [h_log_le_2 α]; linarith [(hb₂ α).2]) Fintype.card_pos st
  obtain ⟨st', hst'⟩ := transfer_along_eq hq s' (approx_bound_fn h η (scale_predicate A (wrapped_shifted_frequency_grid m f)))
  exact ⟨st', fun δ hδ => hst' _ _ _ (h_valuation_iff δ hδ)⟩

end spectral_character_approximation.subexponential_matrix
