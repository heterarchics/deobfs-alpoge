module

public import Proofs.energy_estimate_sieve
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.predicate_height_bounds
public import Proofs.admissible_parameters
public import Proofs.density_sieve_estimate
public import Proofs.embedding_height_approximation
public import Proofs.admissible_function_sieve
public import Proofs.l2_tower_comparison_bound
public import Proofs.free_lattice_independence
public import Proofs.monotone_approximability_radius

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.sieve_weight_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

private theorem o1_upper_bound {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {M t : ℝ} (h_vanishing_condition : 0 ≤ M)
    (hM : M ≤ sc.T ^ (1 / 1000 : ℝ) + 3) (ht : sc.T ≤ t) :
    zmod_equidistribution_main.sieve_decay_power sc 1 + 100 * (M / sc.T) + 100 / t ≤ o₁ sc := by
  have valuation_subring_integral : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le (by positivity) valuation_subring_integral
  have analytic_approx : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) valuation_subring_integral
  set s := sc.T ^ ((1 / 3 : ℝ) ^ 5) with hs
  have h_sqrt_pos_2 : 0 < s := Real.rpow_pos_of_pos h_t_pos_2 _
  have sc_equals_power_s : sc.T = s ^ (243 : ℕ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul h_t_pos_2.le]; norm_num
  have weight_product_bound : zmod_equidistribution_main.sieve_decay_power sc 1 = s⁻¹ ^ (81 : ℕ) := by
    rw [inv_pow, hs, ← Real.rpow_natCast, ← Real.rpow_mul h_t_pos_2.le, ← Real.rpow_neg h_t_pos_2.le, zmod_equidistribution_main.sieve_decay_power]; norm_num
  have ho : o₁ sc = s⁻¹ := by
    rw [o₁, zmod_equidistribution_main.sieve_decay_power, Real.rpow_neg h_t_pos_2.le]
  have h_nonzero_action : 10 ≤ s := by
    by_contra hlt
    push Not at hlt
    have h1 : s ^ 243 < (10 : ℝ) ^ 243 := pow_lt_pow_left₀ hlt h_sqrt_pos_2.le (by norm_num)
    have h2 : (10 : ℝ) ^ 243 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h3 : sc.T < 10 ^ 5000 := by rw [sc_equals_power_s]; exact h1.trans_le h2
    exact absurd valuation_subring_integral (not_le.mpr h3)
  have hMs : M ≤ 2 * s := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ s := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    linarith
  set u := s⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr h_sqrt_pos_2
  have hu1 : u ≤ 1 / 10 := by
    rw [hu, one_div]; exact inv_anti₀ (by norm_num) h_nonzero_action
  have transcendence_basis_implies_intermediate_field_generation : s * u = 1 := mul_inv_cancel₀ h_sqrt_pos_2.ne'
  have h_mem_filter : sc.T⁻¹ = u ^ 243 := by rw [sc_equals_power_s, hu, inv_pow]
  have h_le_submodule : M / sc.T ≤ 2 * u ^ 242 := by
    rw [div_eq_mul_inv, h_mem_filter]
    calc M * u ^ 243 ≤ (2 * s) * u ^ 243 := by gcongr
      _ = 2 * ((s * u) * u ^ 242) := by ring
      _ = 2 * u ^ 242 := by rw [transcendence_basis_implies_intermediate_field_generation, one_mul]
  have htT : 100 / t ≤ 100 * u ^ 243 := by
    rw [← h_mem_filter, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) h_t_pos_2 ht
  have hu2 : u ^ 2 ≤ 1 / 100 := by nlinarith
  have hu3 : u ^ 3 ≤ 1 / 1000 := by nlinarith
  have a1 : u ^ 80 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have a2 : u ^ 241 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have a3 : u ^ 242 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have e1 : u ^ 81 = u * u ^ 80 := by ring
  have e2 : u ^ 242 = u * u ^ 241 := by ring
  have eval_rename_sum_inr_eq_aeval_map : u ^ 243 = u * u ^ 242 := by ring
  have choice_2_aI1_n1_le_k0_2T : u * u ^ 80 ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (a1.trans hu2) hu0.le
  have choice_a_n1_bound : u * u ^ 241 ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (a2.trans hu3) hu0.le
  have card_le_two_pow_T : u * u ^ 242 ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (a3.trans hu3) hu0.le
  rw [weight_product_bound, ho]
  nlinarith

theorem main_sieve_bound_sieve_weight_bounds (hS : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : root_continuity_and_factorization Pl h_pl_type σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.rescale_modulus a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R'' : ℕ}
    (hH : hypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    filter_condition_structure c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → weight_nonvanishing_condition_admissible_function_sieve a ν Hn wi →
    (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' → (R'' : ℝ) ≤ sc.G ^ 7 →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (q α) ∧ zc + c * Real.log sc.T ≤ Real.log (e.rescale_modulus a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.rescale_modulus a q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.rescale_modulus a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ζ : ∀ α, structure_with_cell_distance_bound w sc (q α) (approx_bound_fn h η (step_indicator_matrix A f) α)), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
      zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (construct_energy_bound e h η lam A f))
        (e.box_shift_injective_family hH.inj wi t R'' hH.field_holds_lipschitz_homomorphism_fiber_function (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) lo
        (U - Real.log Hn - 20 * Real.log sc.T) (Θ * Real.sqrt η + 3 * o₁ sc) := by
  obtain ⟨c₀, ideal_restriction_norm_bound⟩ := main_density_estimate_admissible_function_sieve
  refine ⟨c₀ + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_pl_type _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE h_tendsto_2 h_m_le_theta hSup
    h_bound_65 hR1 valuation_compat hq h_m_le_z hlo tail_in_u h_floor_le h_fiber_data sieve_card_bound hUT ζ hζ
  have h_e_eq_zero : filter_condition_structure c₀ Θ sc h η (Fintype.card σ) := filter_condition_structure.mono (Nat.le_succ c₀) hE
  have h_omega_tends_zero : zmod_equidistribution_main.sieve_condition sc := hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have valuation_subring_integral : (10 : ℝ) ^ 5000 ≤ sc.T := h_omega_tends_zero.1
  have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le (by positivity) valuation_subring_integral
  have analytic_approx : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) valuation_subring_integral
  have t_plus_s1_ne : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) valuation_subring_integral
  clear valuation_subring_integral
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have height_of_finite_family_nonneg : sc.T ^ c₀ ≤ (t : ℝ) := (pow_le_pow_right₀ analytic_approx (Nat.le_succ c₀)).trans h_tendsto_2
  have htT : sc.T ≤ (t : ℝ) := by
    have := pow_le_pow_right₀ analytic_approx (Nat.succ_le_succ (Nat.zero_le c₀))
    rw [pow_one] at this
    exact this.trans h_tendsto_2
  have h_t_pos : (0 : ℝ) < t := lt_of_lt_of_le h_t_pos_2 htT
  have hz : ∀ α, Real.log (q α) ≤ z := fun α => (hq α).2.2.1
  have hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hE.size_le_t_pow
  have hG : sc.T ≤ sc.G := sc.t_upper_bound
  have hrange : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (R'' : ℝ) / t := by
    have h_le_submodule : (Fintype.card σ : ℝ) ≤ sc.G := by
      refine hM.trans (le_trans ?_ hG)
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
        _ = sc.T := Real.rpow_one _
    have h_g_le_iterate : 10 ≤ sc.G := le_trans t_plus_s1_ne hG
    have field_descent_to_valuation : (10 : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) h_g_le_iterate 3
    have h5 : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ sc.G ^ 5 := by
      have h_min_spec : (0 : ℝ) ≤ sc.G := le_trans (by norm_num) h_g_le_iterate
      have h_comap_aeval : sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left h_le_submodule h_min_spec
      have h_iso : (10 : ℝ) * 10 ≤ sc.G * sc.G := mul_le_mul h_g_le_iterate h_g_le_iterate (by norm_num) h_min_spec
      have sqrt_card_le : Real.sqrt (Fintype.card σ) ≤ sc.G :=
        Real.sqrt_le_iff.mpr ⟨h_min_spec, by nlinarith⟩
      have h_log_nonneg_57 : Real.log sc.T ≤ sc.G := by
        have := Real.log_le_sub_one_of_pos h_t_pos_2
        linarith
      have h_div_le_self : 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ 60 * (sc.G * sc.G) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul sqrt_card_le h_log_nonneg_57 h_log_abs_norm h_min_spec) (by norm_num)
      have implication_chain_2 : (sc.G * sc.G) * 10 ^ 3 ≤ (sc.G * sc.G) * sc.G ^ 3 :=
        mul_le_mul_of_nonneg_left field_descent_to_valuation (mul_nonneg h_min_spec h_min_spec)
      have : sc.G ^ 5 = (sc.G * sc.G) * sc.G ^ 3 := by ring
      linarith only [h_comap_aeval, h_iso, h_div_le_self, implication_chain_2, this]
    refine h5.trans ?_
    rw [le_div_iff₀ h_t_pos]
    nlinarith
  have almost_every : ∀ v, approximable_by_ball (e.x_implies_M (ν v) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) ((R'' : ℝ) / t)
      (((Fintype.card σ : ℝ) + 3) / sc.T) := fun v =>
    spectral_character_approximation.main_sieve_estimate.monotone_approximability_radius.bounded_coeff_monotone_increasing (embedding_satisfies e ζ hζ (ν v) h_omega_tends_zero hM) hrange
  have h_valuation_iff : zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (step_indicator_matrix A f)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) lo U (zmod_equidistribution_main.sieve_decay_power sc 1) := by
    intro Q _ hQq hq_bound congruence_vanishing_with_moment_data
    have key : ∀ α, Le (zmod_equidistribution_main.zmod_add_from_other_mod (Q α) (q α)) (congruence_vanishing_with_moment_data α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction (ζ α).toapproximation_data_field_sieve_construction (zmod_equidistribution_main.sieve_decay_power sc 1) := by
      intro α
      have hc0 : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr h_t_pos_2
      have h_log_height_nonneg_2 : Q α ≠ 0 := NeZero.ne _
      have : NeZero (Q α * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero h_log_height_nonneg_2 (pow_ne_zero _ hc0.ne')⟩
      have h_ceil_ge_one_3 : (1 : ℝ) ≤ ⌈sc.T⌉₊ := by exact_mod_cast hc0
      have h_ceil_t_bound : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
        have := Nat.ceil_lt_add_one h_t_pos_2.le
        linarith
      have q_pos_3 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero h_log_height_nonneg_2
      have h_log_split : Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) = Real.log (Q α) + 10 * Real.log ⌈sc.T⌉₊ := by
        push_cast
        rw [Real.log_mul q_pos_3.ne' (by positivity), Real.log_pow]
        norm_num
      have h_log_nonneg_71 : 0 ≤ Real.log (⌈sc.T⌉₊ : ℝ) := Real.log_nonneg h_ceil_ge_one_3
      have log_smooth : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
        rw [← Real.log_mul (by norm_num) h_t_pos_2.ne']
        exact Real.log_le_log (by linarith) h_ceil_t_bound
      have h_log_two_nonneg : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
      have h_applied_alpha := hq_bound α
      have log_bound_14 : Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ U + 30 * Real.log sc.T := by
        rw [h_log_split]; nlinarith
      have h_inv_sq_pos : lo ≤ Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
        rw [h_log_split]; nlinarith
      have h_compat_4 := ((hSup (step_indicator_matrix A f α) (hH.ok α)).1 (Q α * ⌈sc.T⌉₊ ^ 10) h_inv_sq_pos log_bound_14).some
      have h_scaled_pow_le : (Q α : ℝ) * sc.T ^ 10 ≤ ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
        push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_t_pos_2.le (Nat.le_ceil _) 10) q_pos_3.le
      exact zmod_equidistribution_main.l2_comparison_with_zeta (fun _ _ => le_rfl) (congruence_vanishing_with_moment_data α) (congruence_vanishing_with_moment_data α) h_scaled_pow_le (log_bound_14.trans hUT) h_compat_4 (hζ α) (hQq α)
        (by linarith [h_applied_alpha.2]) h_omega_tends_zero
    have hpi := spectral_character_approximation.matrix_word_data.le_pi_root_sum_square key
    have hsq : Real.sqrt (∑ _α : σ, zmod_equidistribution_main.sieve_decay_power sc 1 ^ 2) = zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card σ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (show (0 : ℝ) ≤ zmod_equidistribution_main.sieve_decay_power sc 1 from Real.rpow_nonneg h_t_pos_2.le _), mul_comm]
    rw [hsq] at hpi
    exact hpi
  have h_special_eigenvector_2 := ideal_restriction_norm_bound (R' := R'') (o' := ((Fintype.card σ : ℝ) + 3) / sc.T) (δ := zmod_equidistribution_main.sieve_decay_power sc 1) hH h_e_eq_zero height_of_finite_family_nonneg h_m_le_theta hSup h_bound_65 hz
    h_m_le_z hlo hUT tail_in_u (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) almost_every h_valuation_iff
  refine mono_in_U_delta le_rfl ?_ h_special_eigenvector_2
  have := o1_upper_bound h_omega_tends_zero (M := (Fintype.card σ : ℝ) + 3) (by positivity) (by linarith [hM]) htT
  linarith

end spectral_character_approximation.canonical_submodule_pair.sieve_weight_bounds
