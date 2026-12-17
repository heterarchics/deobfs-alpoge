module

public import Proofs.energy_estimate_sieve
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.predicate_height_bounds
public import Proofs.approximation_transfer_2
public import Proofs.admissible_parameters
public import Proofs.admissible_function_sieve
public import Proofs.energy_bound_decay
public import Proofs.diophantine_approximation_exist
public import Proofs.tower_enumeration_construction
public import Proofs.diophantine_existence_bound
public import Proofs.main_estimate_bound_3
public import Proofs.epsilon_height_bounds
public import Proofs.box_projection_bounds
public import Proofs.y_component_independence
public import Proofs.convex_combination_bounds
public import Proofs.uniform_random_extension
public import Proofs.norm_spectral_gap_bound
public import Proofs.character_orthogonality

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.sieve_weight_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem weight_support_bounds {σ : Type} {P : σ → grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hk₀ : 0 ≤ k₀) (hr : Real.exp (k₁ * η) ≤ 1.9) (hP : ∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) :
    ∀ α j μ, approx_bound_fn h η P α j μ ≠ 0 → h ≤ μ ∧ μ ≤ 19 / 10 * h := by
  intro α j μ kernel_nonzero_2
  simp only [approx_bound_fn, grid_function_type.iterative_join] at kernel_nonzero_2
  split_ifs at kernel_nonzero_2 with hμ
  · obtain ⟨hlo, hhi⟩ := (hP α).2.2.2 j _ kernel_nonzero_2
    have obtain_component : 0 < μ / h := div_pos hμ hh
    constructor
    · have h1 : 0 < ⌈Real.log (μ / h) / η⌉ := by omega
      have h2 : 0 < Real.log (μ / h) / η := Int.ceil_pos.1 h1
      have h3 : 0 < Real.log (μ / h) := by
        rw [← div_mul_cancel₀ (Real.log (μ / h)) hη.ne']; exact mul_pos h2 hη
      have h4 : 1 < μ / h := by
        by_contra hc
        push_neg at hc
        have := Real.log_nonpos obtain_component.le hc
        linarith
      exact ((one_lt_div hh).1 h4).le
    · have h1 : ⌈Real.log (μ / h) / η⌉ ≤ k₁ := by omega
      have h2 : Real.log (μ / h) / η ≤ k₁ := Int.ceil_le.1 h1
      have h3 : Real.log (μ / h) ≤ k₁ * η := (div_le_iff₀ hη).1 h2
      have h4 : μ / h ≤ Real.exp (k₁ * η) := (Real.log_le_iff_le_exp obtain_component).1 h3
      norm_num at hr
      have h5 : μ / h ≤ 19 / 10 := by linarith
      exact (div_le_iff₀ hh).1 h5
  · exact absurd rfl kernel_nonzero_2

theorem eval_one_returns_value {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : root_continuity_and_factorization Pl h_pl_type σ) (Q : σ → ℕ) (α : σ) : e.rescale_modulus 1 Q α = Q α := by
  unfold root_continuity_and_factorization.rescale_modulus
  split <;> simp

theorem weight_construction_preserves_value {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : root_continuity_and_factorization Pl h_pl_type σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (i : h_pl_type) :
    approx_bound_fn h η (construct_energy_bound e h η lam A f) (e (Sum.inr i)) = approx_bound_fn h η (step_indicator_matrix A f) (e (Sum.inr i)) := by
  funext j μ
  simp [approx_bound_fn, construct_energy_bound, root_continuity_and_factorization.conditional_perturbation, grid_function_type.iterative_join]

theorem dist_triangle_inequality_variant {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {x x' : w.A.M.F} {d : ℝ} (h : dist x x' ≤ d) : norm_from_origin x ≤ d + norm_from_origin x' := by
  rw [← zmod_equidistribution_main.crt_combining_and_approximation_framework.dist_zero_eq_norm_spectral_gap_y_bound x, ← zmod_equidistribution_main.crt_combining_and_approximation_framework.dist_zero_eq_norm_spectral_gap_y_bound x']
  linarith [dist_triangle x x' 0]

theorem lower_bound_on_o1 {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {t : ℝ} (ht : sc.T ≤ t) : 2 / t ≤ o₁ sc := by
  have analytic_approx : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have cumulative_implication : (4 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (4 : ℝ) ≤ 10).trans (le_self_pow₀ (by norm_num) (by norm_num))) analytic_approx
  clear analytic_approx
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) cumulative_implication
  have ho : o₁ sc = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := rfl
  have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := this
      _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) cumulative_implication (by norm_num)
  have h3 : sc.T ^ (1 / 2 : ℝ) ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) :=
    Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) cumulative_implication) (by norm_num)
  have h4 : sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) * sc.T⁻¹ = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add valuation_subring_integral]; ring_nf
  have height_of_finite_family_nonneg : 0 < t := lt_of_lt_of_le valuation_subring_integral ht
  rw [ho, ← h4]
  calc 2 / t ≤ 2 / sc.T := div_le_div_of_nonneg_left (by norm_num) valuation_subring_integral ht
    _ = 2 * sc.T⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) * sc.T⁻¹ :=
        mul_le_mul_of_nonneg_right (h2.trans h3) (inv_nonneg.2 valuation_subring_integral.le)

theorem le_o1 {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) : zmod_equidistribution_main.sieve_decay_power sc 4 ≤ o₁ sc := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  unfold o₁ zmod_equidistribution_main.sieve_decay_power
  exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)

theorem sqrt_m_times_le_o1 {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {M : ℝ} (hM1 : 1 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Real.sqrt M * zmod_equidistribution_main.sieve_decay_power sc 1 ≤ o₁ sc := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have hS : Real.sqrt M ≤ M :=
    calc Real.sqrt M ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = M := Real.sqrt_sq (by linarith)
  unfold o₁ zmod_equidistribution_main.sieve_decay_power
  calc Real.sqrt M * sc.T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 1)) :=
        mul_le_mul_of_nonneg_right (hS.trans hM) (Real.rpow_nonneg valuation_subring_integral.le _)
    _ = sc.T ^ ((1 / 1000 : ℝ) + -((1 / 3 : ℝ) ^ 1)) := (Real.rpow_add valuation_subring_integral _ _).symm
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)

theorem thirty_m_over_t_le_o1 {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {M t : ℝ} (omega1_relation : 0 ≤ M) (hM : M ≤ sc.T)
    (ht : sc.T ^ 3 ≤ t) : 30 * M / t ≤ o₁ sc := by
  have sc_threshold_lower : (15 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (15 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have height_of_finite_family_nonneg : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1 : 30 * M / t ≤ 2 / sc.T := by
    rw [div_le_div_iff₀ height_of_finite_family_nonneg valuation_subring_integral]
    have h2 : 30 * M * sc.T ≤ 30 * sc.T * sc.T := by nlinarith
    have h3 : 30 * sc.T * sc.T ≤ 2 * sc.T ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left sc_threshold_lower (sq_nonneg sc.T)]
    linarith
  exact h1.trans (lower_bound_on_o1 hT le_rfl)

theorem main_counting_bound_sieve_weight_bounds (hS : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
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
    1 ≤ Fintype.card σ →
    ∀ (ζ : ∀ α, structure_with_cell_distance_bound w sc (q α) (approx_bound_fn h η (step_indicator_matrix A f) α)), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
      ∀ X : product_finite_type → Box (e.rescale_modulus a q), uniform_random_variable X →
        norm_from_origin ((e.box_shift_injective_family hH.inj wi t R'' hH.field_holds_lipschitz_homomorphism_fiber_function (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)).Y X) ≤
          Real.sqrt (∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (approx_bound_fn h η (construct_energy_bound e h η lam A f) α)
            (approx_bound_fn h η (construct_energy_bound e h η lam A f) α)) +
          Θ ^ c * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ) := by
  obtain ⟨power_of_two_bound_approximation_framework, hW⟩ := main_estimate_bound.main_estimate_bound_2 hS
  obtain ⟨tower_height_base, hB⟩ := epsilon_sqrt_height_bounds.box_height_comparison hS
  obtain ⟨cF, hF⟩ := tower_construction.main_tower_bound
  obtain ⟨conditional_weight_function, h_t_2⟩ := diophantine_existence_bound.main_existence_diophantine_bound
  obtain ⟨cS, graded_ring_inst⟩ := diophantine_approximation_main_results.main_approximation_existence_diophantine_approximation_main_results (power_of_two_bound_approximation_framework + tower_height_base + 4)
  refine ⟨cS + 2 * (power_of_two_bound_approximation_framework + tower_height_base + 4) + 2 * cF + conditional_weight_function + 4, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_pl_type _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE htT h_m_le_theta
    hSup hP hR1 valuation_compat _ _ _ _ six_fifths_q_le_pow5 h_one_le_lo_cubed h_nonvanishing_10 hUT hσ1 ζ hζ X hX
  classical
  set C := cS + 2 * (power_of_two_bound_approximation_framework + tower_height_base + 4) + 2 * cF + conditional_weight_function + 4 with hC
  letI : Fintype h_pl_type := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  haveI : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  have h_omega_tends_zero : zmod_equidistribution_main.sieve_condition sc := hH.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have sc_threshold_lower : (15 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (15 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_omega_tends_zero.1
  have log_five_le_four : 5000 * Real.log 10 ≤ Real.log sc.T := by
    have h5 := Real.log_le_log (by positivity) h_omega_tends_zero.1
    rw [Real.log_pow] at h5
    push_cast at h5
    exact h5
  have h_one_le_sc_t : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos h_one_le_sc_t
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg h_one_le_sc_t
  have valuation_compat_3 : C ≠ 0 := by omega
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ n : ℕ, n ≤ C → (n : ℝ) * Real.log sc.T ≤ (C : ℝ) * Real.log sc.T :=
    fun n hn => mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_log_abs_norm
  have t_pow_le_truncation : ∀ n : ℕ, n ≤ C → sc.T ^ n ≤ (t : ℝ) := fun n hn => (pow_le_pow_right₀ h_one_le_sc_t hn).trans htT
  have h_tendsto_2 : sc.T ≤ (t : ℝ) := (le_self_pow₀ h_one_le_sc_t valuation_compat_3).trans htT
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ t := h_one_le_sc_t.trans h_tendsto_2
  have norm_le_one_2 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ h_one_le_sc_t) hE.t_upper_bound
  have one_le_ht : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 h_one_le_sc_t
  have ht_le_g : h * sc.T ≤ sc.G := (le_self_pow₀ one_le_ht valuation_compat_3).trans hE.threshold_bound_5
  have h_ideal_gen_prop : sc.T ≤ sc.G := le_trans (le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2) ht_le_g
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := h_one_le_sc_t.trans h_ideal_gen_prop
  have h_min_spec : (0 : ℝ) ≤ sc.G := by linarith
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ1
  have h_le_submodule : (Fintype.card σ : ℝ) ≤ sc.T := hE.size_le_t_pow.trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le h_one_le_sc_t (by norm_num : (1 / 1000 : ℝ) ≤ 1))
  have transition_matrix_existence : 0 < k := by have := hH.cur_k_pow_60_le_T; omega
  have hn_ge_one : (1 : ℝ) ≤ Hn := by
    have h1 := hH.nodes ⟨0, transition_matrix_existence⟩
    have h2 : (1 : ℝ) ≤ (ν ⟨0, transition_matrix_existence⟩ : ℝ) := by exact_mod_cast h1.1
    linarith [h1.2]
  have h_k_times_hundred_le : (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hH.tail_span_le_full_span.trans (Real.rpow_le_rpow_of_exponent_le h_one_le_sc_t (by norm_num))
  obtain ⟨wi', h_fourth_component_10⟩ : ∃ wi' : ℤ, wi' = ⌊Hn⌋ := ⟨_, rfl⟩
  have remaining_component : ∀ v, ν v ≤ wi' := fun v => by rw [h_fourth_component_10]; exact Int.le_floor.2 (hH.nodes v).2
  have wi_ge_one : 1 ≤ wi' := le_trans (hH.nodes ⟨0, transition_matrix_existence⟩).1 (remaining_component _)
  have wi_le_hn : (wi' : ℝ) ≤ Hn := by rw [h_fourth_component_10]; exact Int.floor_le Hn
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = wi' + 1 := ⟨_, rfl⟩
  have h_exp_bound_35 : (s : ℝ) ≤ Hn + 1 := by rw [hs]; push_cast; linarith
  have hs0 : (0 : ℝ) ≤ s := by
    have : (1 : ℝ) ≤ wi' := by exact_mod_cast wi_ge_one
    rw [hs]; push_cast; linarith
  have h_val_bound_11 : good_point_condition_predicate_height_bounds ν (s, 1) := ⟨by simp, fun v => by have := remaining_component v; show s - ν v * 1 ≠ 0; omega⟩
  have flat_instance : (1 : ℝ) ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
    have : (1 : ℕ) ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow h_one_le_sc_t (by norm_num))
    exact_mod_cast this
  have ceil_le_h_add_one : Hn ≤ Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  obtain ⟨g, Q, h_log_height_nonneg_2, deriv_adjoin, -, parameter_constraints_main, h_beta_in_g, hCS, log_p_le_bound, h_final_property⟩ :=
    graded_ring_inst (w := w) hH (hE.mono (by omega)) hSup
      (fun α => by have := (six_fifths_q_le_pow5 α).1; have := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat cS (by omega); linarith) h_one_le_lo_cubed
      (fun α => by have := h_nonvanishing_10 α; have := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat cS (by omega); linarith) hUT hn_ge_one
  haveI := h_log_height_nonneg_2
  have matrix_bundle_2 : ∀ α, w.field_sieve_data sc (Q α) (approx_bound_fn h η (step_indicator_matrix A f) α) := fun α => Classical.choice (h_final_property α)
  have h_power_bound_17 : ∀ n : ℕ, 2 * n ≤ C → ((t : ℝ) * sc.G * sc.T) ^ n ≤ sc.ω.Λ := fun n hn => by
    have h1 : (t : ℝ) * sc.T ≤ sc.G := (mul_le_mul_of_nonneg_right hH.neighborhood_ordering_transitivity valuation_subring_integral.le).trans ht_le_g
    have h2 : (t : ℝ) * sc.G * sc.T ≤ sc.G ^ 2 :=
      calc (t : ℝ) * sc.G * sc.T = sc.G * ((t : ℝ) * sc.T) := by ring
        _ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left h1 h_min_spec
        _ = sc.G ^ 2 := by ring
    calc ((t : ℝ) * sc.G * sc.T) ^ n ≤ (sc.G ^ 2) ^ n :=
          pow_le_pow_left₀ (mul_nonneg (mul_nonneg (NNReal.coe_nonneg t) h_min_spec) valuation_subring_integral.le) h2 n
      _ = sc.G ^ (2 * n) := by rw [← pow_mul]
      _ ≤ sc.G ^ C := pow_le_pow_right₀ wronskian_valuation_bounds_2 hn
      _ ≤ sc.ω.Λ := hE.g_power_le_omega
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun o => e.ex a wi (X o) := composition_preserves_property_predicate_height_bounds (e.box_lifting_is_valid hH.field_holds_lipschitz_homomorphism_fiber_function wi) X hX
  have c1 := box_projection_counting.box_counting_bound (w := w) hH.field_holds_lipschitz_homomorphism_fiber_function hH.a_prime_bound hP.1 hP.2.1 hn_ge_one hH.U36_one_plus_U_bound hH.distance_p1X_2L hH.quadratic_form_eq
    hH.weight_nonneg_x hH.inj t R'' (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) X hX
  have good_point_height : good_point_condition_predicate_height_bounds ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by ring⟩, fun v => ?_⟩
    have h1 := hP.2.2 v
    show (a : ℤ) * wi + 1 - ν v * a ≠ 0
    intro h0
    exact h1 (by linear_combination h0)
  have c2 := good_point_evaluation_properties.y_independent_of_point_choice hH.inj good_point_height h_val_bound_11 t R''
    (fun v => e.x_implies_M (ν v) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) (fun o => e.ex a wi (X o)) one_point_weighted_sum_probabilistic_independence_bounds
  have box_extension_bound : ∀ v, corner_distance_structure (e.x_implies_M (ν v) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction))
      (global_zeta_properties.step_intersection e (fun α => (matrix_bundle_2 α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v) q)
      (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) := fun v =>
    hW (power_of_two_bound_approximation_framework + tower_height_base + 4) (by omega) w sc g parameter_constraints_main h_beta_in_g e _ m 0 k₁.toNat 5 q Q _ hCS matrix_bundle_2 ζ hζ
      (by have := (hH.nodes v).1; omega) (hH.nodes v).2 ceil_le_h_add_one hH.U36_one_plus_U_bound hH.distance_p1X_2L hH.quadratic_form_eq hH.weight_nonneg_x
  have matrix_divisibility_implies_subspace_preservation := sieve_weight_bounds.dist_triangle_inequality_variant (matrix_word_data.corner_distance_structure.to_multilinear_map hH.inj h_val_bound_11 transition_matrix_existence hH.good_regime_t_positive R'' box_extension_bound _ one_point_weighted_sum_probabilistic_independence_bounds)
  haveI : Nonempty (Box Q) := ⟨fun _ => 0⟩
  obtain ⟨B', hB'⟩ := main_structure_spectral_character_approximation.approximation_distance_bounds_2.extension_of_property (Θ := Box Q) (fun o => e.ex a wi (X o)) one_point_weighted_sum_probabilistic_independence_bounds
  have h_omega_bound_2 : uniform_random_variable (shifted_pair B' fun o => e.ex a wi (X o)) := index_pairing_independence.pairwise_indep_symm hB'
  have four_element_fin_vector := hB (power_of_two_bound_approximation_framework + tower_height_base + 4) (by omega) w sc g parameter_constraints_main h_beta_in_g e _ m 0 k₁.toNat 5 q Q _ hCS h (19 / 10 * h)
    (weight_support_bounds (by linarith) hH.h_eta_pos_4 hH.k0_nonneg_2 hH.ratio hH.ok) le_rfl (by linarith) matrix_bundle_2 ν hH.inj hH.cur_k_pow_60_le_T h_k_times_hundred_le
    (fun v => by
      have h1 : (1 : ℝ) ≤ ν v := by exact_mod_cast (hH.nodes v).1
      have h2 := (hH.nodes v).2
      rw [abs_le]; constructor <;> linarith)
    t (t_pow_le_truncation _ (by omega)) hH.neighborhood_ordering_transitivity (by rw [← hH.log_sum_expansion]; linarith [hH.group_order_times_T_power_bound]) (h_power_bound_17 _ (by omega)) R'' hR1 valuation_compat
    s h_val_bound_11 (by rw [abs_le]; constructor <;> linarith) B' _ h_omega_bound_2
  have h_param_bounds : e.parameter_constraints_modular_lift_approximations 1 Q := ⟨le_rfl, fun _ => one_dvd _⟩
  haveI : ∀ α, NeZero (e.rescale_modulus 1 Q α) := fun α => ⟨by rw [eval_one_returns_value]; exact NeZero.ne _⟩
  haveI : Nonempty (Box (e.rescale_modulus 1 Q)) := ⟨fun _ => 0⟩
  obtain ⟨V, hV⟩ := main_structure_spectral_character_approximation.approximation_distance_bounds_2.extension_of_property (Θ := Box (e.rescale_modulus 1 Q)) X hX
  have hX' : uniform_random_variable V := composition_preserves_property_predicate_height_bounds matrix_word_data.prod_snd_is_valid (fun o => (X o, V o)) hV
  have J' : ∀ α, w.field_sieve_data sc (e.rescale_modulus 1 Q α) (approx_bound_fn h η (construct_energy_bound e h η lam A f) α) := fun α =>
    Classical.choice ((hSup _ (constructed_energy_bound_satisfies_parameter_constraints hH α)).1 (e.rescale_modulus 1 Q α) (by rw [eval_one_returns_value]; exact (log_p_le_bound α).1)
      (by rw [eval_one_returns_value]; linarith [(log_p_le_bound α).2.1]))
  have h_approx_cond_12 : ∀ π, w.field_sieve_data sc (Q (e.lo π)) (approx_bound_fn h η (construct_energy_bound e h η lam A f) (e.lo π)) := fun π =>
    Classical.choice ((hSup _ (constructed_energy_bound_satisfies_parameter_constraints hH (e.lo π))).1 (Q (e.lo π)) (log_p_le_bound _).1
      (by linarith [(log_p_le_bound (e.lo π)).2.1]))
  have one_le_h : hypotheses sc h η m k₀ k₁ e f A q 1 ν Hn J ϖ lam t :=
    { hH with field_holds_lipschitz_homomorphism_fiber_function := ⟨le_rfl, fun _ => one_dvd _⟩, a_prime_bound := by norm_num }
  have hP1 : weight_nonvanishing_condition_admissible_function_sieve 1 ν Hn wi' := ⟨by omega, wi_le_hn, fun v => by have := remaining_component v; push_cast; omega⟩
  have hprime := h_t_2 (w := w) one_le_h (hE.mono (by omega)) h_m_le_theta (t_pow_le_truncation conditional_weight_function (by omega)) hP1
  have beta_in_t : sc.T ^ 4 ≤ (g.β * sc.T) ^ (power_of_two_bound_approximation_framework + tower_height_base + 4) := by
    rw [deriv_adjoin]
    exact (pow_le_pow_right₀ h_one_le_sc_t (by omega)).trans
      (pow_le_pow_left₀ valuation_subring_integral.le (le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2) _)
  have h_bound_71 : ∀ π, Hn * sc.T ^ 4 * (Q (e.lo π) : ℝ) ≤ Q (e.up π) := fun π => by
    have h1 := hCS.j_n_bound π
    have h2 : Hn * sc.T ^ 4 ≤ (Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) * (g.β * sc.T) ^ (power_of_two_bound_approximation_framework + tower_height_base + 4) * 1 := by
      rw [mul_one]
      exact mul_le_mul ceil_le_h_add_one beta_in_t (by positivity) (add_nonneg (by linarith) (Nat.cast_nonneg _))
    exact (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)).trans h1
  have r_sigma_pos : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R'' := by
    have g_le_t : (t : ℝ) ≤ t * sc.G := le_mul_of_one_le_right (NNReal.coe_nonneg t) wronskian_valuation_bounds_2
    have hA : (t : ℝ) * (2 * sc.G + 1) + 4 ≤ 7 * t * sc.G := by linarith
    have h_derivation_bounds : (7 : ℝ) ≤ sc.G ^ 3 :=
      ((by norm_num : (7 : ℝ) ≤ 15).trans (sc_threshold_lower.trans h_ideal_gen_prop)).trans
        (le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num))
    have h_p_adic_completion : sc.G * (7 * t * sc.G) ≤ t * sc.G ^ 5 := by
      have := mul_le_mul_of_nonneg_left h_derivation_bounds (by positivity : (0 : ℝ) ≤ t * sc.G ^ 2)
      linarith
    calc (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4)
        ≤ sc.G * ((t : ℝ) * (2 * sc.G + 1) + 4) := mul_le_mul_of_nonneg_right (h_le_submodule.trans h_ideal_gen_prop)
          (add_nonneg (mul_nonneg (NNReal.coe_nonneg t) (by linarith)) (by norm_num))
      _ ≤ sc.G * (7 * t * sc.G) := mul_le_mul_of_nonneg_left hA h_min_spec
      _ ≤ t * sc.G ^ 5 := h_p_adic_completion
      _ ≤ R'' := by linarith
  have bounded_integer_matrix_span := hF (w := w) e h_param_bounds (by norm_num) h_omega_tends_zero hE.size_le_t_pow hH.inj hH.cur_k_pow_60_le_T h_k_times_hundred_le hH.nodes wi' (by omega) wi_le_hn
    (fun v => by have := remaining_component v; push_cast; omega) hH.log_hn_bound_2 h_bound_71 t (by exact_mod_cast height_eq_one_when_in_ring) (h_power_bound_17 cF (by omega))
    R'' r_sigma_pos (st := approx_bound_fn h η (step_indicator_matrix A f)) (st' := approx_bound_fn h η (construct_energy_bound e h η lam A f))
    (weight_construction_preserves_value e h η lam A f) matrix_bundle_2 J' h_approx_cond_12 (Θ * Real.sqrt η / 2) hprime
    (hE.linear_log_cubic_bound.trans (inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ h_one_le_sc_t (by omega))))
  have not_is_field := bounded_integer_matrix_span V hX'
  have frame_height_bound : ((((1 : ℕ) : ℤ) * wi' + 1, ((1 : ℕ) : ℤ)) : ℤ × ℤ) = (s, 1) := by rw [hs]; simp
  rw [frame_height_bound] at not_is_field
  have h_nonzero_points_sum : dist ((to_multilinear_map hH.inj (s, 1) t R'' fun v => global_zeta_properties.lift_zmod_to_box e (fun α => (matrix_bundle_2 α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y
      fun o => e.ex 1 wi' (V o))
      ((box_surjectivity_constructions.encoding_sum_construction e h_param_bounds (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y V) ≤
      Real.sqrt (Fintype.card Pl) * (Θ * Real.sqrt η / 2 + o₁ sc + 30 / t) +
        Fintype.card σ * (zmod_equidistribution_main.sieve_decay_power sc 1 + 30 / t) := not_is_field
  have h_matching_2 : uniform_random_variable fun o => e.ex 1 wi' (V o) := composition_preserves_property_predicate_height_bounds (e.box_lifting_is_valid h_param_bounds wi') V hX'
  have hAdd : uniform_random_variable fun o => zmod_shift_add (B' o) (e.ex a wi (X o)) :=
    composition_preserves_property_predicate_height_bounds global_zeta_properties.box_pair_to_product_map (shifted_pair B' fun o => e.ex a wi (X o)) h_omega_bound_2
  have linear_bound_coefficient := matrix_word_data.y_image_constant
    (to_multilinear_map hH.inj (s, 1) t R'' fun v => global_zeta_properties.lift_zmod_to_box e (fun α => (matrix_bundle_2 α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)) _ _ hAdd h_matching_2
  have main_result_9 := sieve_weight_bounds.dist_triangle_inequality_variant h_nonzero_points_sum
  have main_classification_result := convex_set_product_eval_bounds.box_sum_sqrt_bound e h_param_bounds h_omega_tends_zero hE.size_le_t_pow J' h_approx_cond_12 V hX'
  have eq_inv_right : 2 * (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    have : 2 * Fintype.card Pl ≤ Fintype.card σ := by omega
    exact_mod_cast this
  have hΘ : (17 : ℝ) ≤ Θ := by
    have h2 : Real.log 2 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    have h3 := Real.log_two_gt_d9
    linarith [hE.base_log_T_leq_log_hT]
  have omega1_relation : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have hS1 : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hM1
  have two_p_ne_zero : Real.sqrt (2 * Fintype.card Pl) ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_le_sqrt eq_inv_right
  have hP' : Real.sqrt (Fintype.card Pl) ≤ Real.sqrt (Fintype.card σ : ℝ) :=
    Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card Pl)])
  have h_o_nonneg : 0 ≤ o₁ sc := Real.rpow_nonneg valuation_subring_integral.le _
  have h_cc_nonzero : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have h_lower_bound_40 := lower_bound_on_o1 h_omega_tends_zero (le_refl sc.T)
  have lower_bound_o1 := lower_bound_on_o1 h_omega_tends_zero h_tendsto_2
  have val_one_implies_zero := le_o1 h_omega_tends_zero
  have h_sqrt_bound_14 := sqrt_m_times_le_o1 h_omega_tends_zero hM1 hE.size_le_t_pow
  have h_thirty_m_over_t := thirty_m_over_t_le_o1 h_omega_tends_zero omega1_relation h_le_submodule (t_pow_le_truncation 3 (by omega))
  have t_pow_bound_2 : 30 / (t : ℝ) ≤ o₁ sc :=
    le_trans (div_le_div_of_nonneg_right (by linarith) (NNReal.coe_nonneg t)) h_thirty_m_over_t
  have h_cs_plus_le_theta : Θ ≤ Θ ^ C := le_self_pow₀ (by linarith) valuation_compat_3
  have f1 := mul_le_mul_of_nonneg_right two_p_ne_zero hH.weight_nonneg_x
  have f2 : 20 * Real.sqrt (Fintype.card σ : ℝ) / sc.T ≤ 10 * Real.sqrt (Fintype.card σ : ℝ) * o₁ sc :=
    calc 20 * Real.sqrt (Fintype.card σ : ℝ) / sc.T = 10 * Real.sqrt (Fintype.card σ : ℝ) * (2 / sc.T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_lower_bound_40 (by linarith)
  have swap_first_second_components := mul_le_mul_of_nonneg_right hP'
    (add_nonneg (add_nonneg (div_nonneg (mul_nonneg (by linarith) h_cc_nonzero) (by norm_num)) h_o_nonneg)
      (div_nonneg (by norm_num) (NNReal.coe_nonneg t)) : (0 : ℝ) ≤ Θ * Real.sqrt η / 2 + o₁ sc + 30 / t)
  have pair_four_eq_and := mul_le_mul_of_nonneg_left t_pow_bound_2 hS0
  have pair_five_eq_ex : (Fintype.card σ : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 ≤ Real.sqrt (Fintype.card σ : ℝ) * o₁ sc :=
    calc (Fintype.card σ : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1
        = Real.sqrt (Fintype.card σ : ℝ) * (Real.sqrt (Fintype.card σ : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1) := by
          rw [← mul_assoc, Real.mul_self_sqrt omega1_relation]
      _ ≤ _ := mul_le_mul_of_nonneg_left h_sqrt_bound_14 hS0
  have G_property_6 : (Fintype.card σ : ℝ) * (30 / t) ≤ o₁ sc :=
    calc (Fintype.card σ : ℝ) * (30 / t) = 30 * Fintype.card σ / t := by ring
      _ ≤ _ := h_thirty_m_over_t
  have G_property_7 : o₁ sc ≤ Real.sqrt (Fintype.card σ : ℝ) * o₁ sc := le_mul_of_one_le_left h_o_nonneg hS1
  have g1 := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ Θ ^ C by linarith) (mul_nonneg hH.weight_nonneg_x hS0)
  have g2 := mul_le_mul_of_nonneg_right (show Θ / 2 ≤ Θ ^ C by linarith) (mul_nonneg h_cc_nonzero hS0)
  have eta2_over_eta3_cubed := mul_le_mul_of_nonneg_right (show (17 : ℝ) ≤ Θ ^ C by linarith) (mul_nonneg h_o_nonneg hS0)
  linarith

end spectral_character_approximation.canonical_submodule_pair.sieve_weight_bounds
