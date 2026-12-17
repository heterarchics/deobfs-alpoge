module

public import Proofs.riemann_sum_threshold
public import Proofs.sieve_bilinear_integral_bound
public import Proofs.fold_sum_distance_identities
public import Proofs.approximate_linear_combination
public import Proofs.good_exponent_existence
import Proofs.weighted_sum_step_decomposition
import Proofs.pairwise_independence_sum

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.entropy_partition_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

private theorem exponential_partition_membership (g : Parameters) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.pairing_map i := by
  simp only [Parameters.pairing_map, Set.mem_Ioc, le_refl, and_true]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right (by linarith) g.h_eta_pos_4)) g.beta_pos_x

private theorem simple_function_partition_decomposition {g : Parameters} {a : ℕ → ℝ → ℝ≥0} (ht : g.consistent_weighting a) (m : ℕ) :
    a m = fun μ => ∑ i ∈ Finset.range g.K,
      (g.pairing_map i).indicator (fun _ => a m (g.β * Real.exp ((i + 1) * g.η))) μ := by
  funext μ
  by_cases h : ∃ i < g.K, μ ∈ g.pairing_map i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hμ]
      exact ht.1 m i hi μ hμ _ (exponential_partition_membership g i)
    · intro j _ hji
      exact Set.indicator_of_notMem (Set.disjoint_left.1 (Parameters.disjoint_intervals g (Ne.symm hji)) hμ) _
    · intro hi'
      exact absurd (Finset.mem_range.2 hi) hi'
  · push_neg at h
    rw [ht.2 m μ h]
    exact (Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (h i (Finset.mem_range.1 hi)) _).symm

private theorem simple_function_measurable {g : Parameters} {a : ℕ → ℝ → ℝ≥0} (ht : g.consistent_weighting a) (m : ℕ) :
    Measurable (a m) := by
  rw [simple_function_partition_decomposition ht m]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_Ioc

private theorem linear_combination_simple_functions {g : Parameters} {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) {b : ι → ℕ → ℝ → ℝ≥0}
    (ht : ∀ i, g.consistent_weighting (b i)) : g.consistent_weighting (fun m μ => ∑ i ∈ s, c i * b i m μ) := by
  constructor
  · intro m j hj μ hμ μ' hμ'
    exact Finset.sum_congr rfl fun i _ => by rw [(ht i).1 m j hj μ hμ μ' hμ']
  · intro m μ hμ
    exact Finset.sum_eq_zero fun i _ => by rw [(ht i).2 m μ hμ, mul_zero]

set_option maxHeartbeats 800000 in
theorem frame_approximation_theorem (hH : uniform_nonempty_property) : ∀ c₀ c_prime : ℕ, ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' →
    ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ), approx_condition_D c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ) [∀ α, NeZero (q α)],
      Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (L : ℕ), S ^ 7 ≤ L → (L : ℝ) ≤ 2 * S ^ 7 →
    ∃ sc' : sieve_parameter_context, sc'.n = sc.n ∧ sc'.T = sc.T ∧ sc'.Y = sc.Y ∧ approx_condition_D c₀ sc' g S z ∧ approx_condition_D c_prime sc' g S z ∧
      ∃ h_j_in_adjoin : ∀ α (l : Fin L), w.field_sieve_data sc' (q α) (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).iterative_join,
      ∀ X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1), uniform_random_variable (fun ω k => X k ω) →
        dist (w.build_mf_from_j_x N J X) (span_of_finset_pairwise Finset.univ fun l : Fin L => (L : ℝ≥0)⁻¹ • w.build_mf_from_j_x N (fun α => h_j_in_adjoin α l) X) ≤
          Real.sqrt (Fintype.card σ * N) / S ^ 6 := by
  obtain ⟨cF, h_main_hypothesis_4⟩ := nonempty_solution_under_galois hH
  intro c₀ c_prime
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = c₀ + c_prime + 4 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = r * cF := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = c₀ + c_prime + u + 1 := ⟨_, rfl⟩
  refine ⟨20 * (k + 2 * r + 3) + u + 30, ?_⟩
  intro c' hc' w sc g S z hM σ _ _ N a q Ω _ h_extra_hypothesis_4 J L complexification_tensor_lift hL2
  obtain ⟨⟨⟨h_ramification_tower, term_dkpmwk⟩, hW⟩, h_z_lower, h_witness_3, hST, hnz, log_height_bound_9, k_subset_s, exp_nilpotent_intertiner, hη, h_continuous_on_2⟩ := hM
  obtain ⟨zero_locus_subset, h_wy_decomp, h_decomp_13, id_decomposition, h_w_component, h_w_decomp, h_remaining_8, hWY⟩ := id hW
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have pow_le_sc_t : ∀ j, j ≤ c' → S ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ hS1 hj).trans hST
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have valuation_power_ratio_2 : (10 : ℝ) ^ 6 ≤ sc.T := by
    have h := pow_le_sc_t 3 (by omega)
    have h' : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    norm_num at h' ⊢
    linarith
  have hβ : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx).trans h_decomp_13
  have beta_ne_zero : (0 : ℝ) ≤ g.β := by linarith
  have hX1 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ analytic_approx
  have h_log_height_nonneg_4 : (0 : ℝ) < g.β * sc.T := by linarith
  have mul_support_subset : ∀ j : ℕ, sc.T ^ j ≤ (g.β * sc.T) ^ j := fun j =>
    pow_le_pow_left₀ valuation_subring_integral.le (le_mul_of_one_le_left valuation_subring_integral.le hβ) j
  have pow_le_pow_x : g.β * sc.T ^ r ≤ (g.β * sc.T) ^ r := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by omega)) (pow_nonneg valuation_subring_integral.le r)
  have h_det_unit : (g.β * sc.T ^ r) ^ cF ≤ (g.β * sc.T) ^ u := by
    rw [hu, pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg beta_ne_zero (pow_nonneg valuation_subring_integral.le r)) pow_le_pow_x cF
  have h_mem_filter : (sc.T ^ r) ^ cF ≤ sc.T ^ c' := by
    rw [← pow_mul, ← hu]
    exact pow_le_pow_right₀ analytic_approx (by omega)
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
  have h_card_bound_8 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
  have h_lo_bounded : sc.lo ≤ sc.Y := (sc.scaled_component_has P hP).1.trans (sc.scaled_component_has P hP).2
  have h_r_bound_le_qy : (1 : ℝ) ≤ sc.Y := le_trans (by norm_num) (h_card_bound_8.trans (sc.scaled_component_has P hP).2)
  have h_log_y_eq : Real.log sc.Y ≤ sc.T := by
    have h0 := Real.log_nonneg h_r_bound_le_qy
    have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
    nlinarith [sc.log_bound_34]
  have h_comm_bound : (1 : ℝ) ≤ L := le_trans (one_le_pow₀ hS1) complexification_tensor_lift
  have l_pos : (0 : ℝ) < L := by linarith
  have h_one_le_l_2 : 1 ≤ L := by exact_mod_cast h_comm_bound
  have h_le_smul_symm : (L : ℝ) ≤ sc.T := by
    refine hL2.trans (le_trans ?_ (pow_le_sc_t 8 (by omega)))
    calc 2 * S ^ 7 ≤ S * S ^ 7 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hS0.le 7)
      _ = S ^ 8 := by ring
  have l_nonzero_on_ball : (L : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 h_one_le_l_2)
  have hee : sc.e ≤ (sc.T ^ r)⁻¹ := h_ramification_tower.trans (inv_anti₀ (pow_pos valuation_subring_integral r) (pow_le_pow_right₀ analytic_approx (by omega)))
  have h_iterate_le : sc.T ≤ (g.β * sc.T) ^ k :=
    (le_mul_of_one_le_left valuation_subring_integral.le hβ).trans (le_self_pow₀ hX1 (by omega))
  have h_inv_t_le_one : (sc.T ^ r)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]
    exact inv_anti₀ valuation_subring_integral (le_self_pow₀ analytic_approx (by omega))
  have hτ' : sc.τ ≤ ((sc.T ^ r)⁻¹ / sc.T) ^ 4 :=
    sc.tau_le_bound_2.trans (pow_le_pow_left₀ (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le) (div_le_div_of_nonneg_right hee valuation_subring_integral.le) 4)
  have h_lambda_nonneg_2 : ((g.β * sc.T) ^ k / (sc.T ^ r)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc ((g.β * sc.T) ^ k * sc.T ^ r) ^ 20 ≤ ((g.β * sc.T) ^ k * (g.β * sc.T) ^ r) ^ 20 :=
          pow_le_pow_left₀ (mul_nonneg (pow_nonneg h_log_height_nonneg_4.le k) (pow_nonneg valuation_subring_integral.le r))
            (mul_le_mul_of_nonneg_left (mul_support_subset r) (pow_nonneg h_log_height_nonneg_4.le k)) 20
      _ = (g.β * sc.T) ^ (20 * (k + r)) := by ring
      _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
      _ ≤ sc.ω.Λ := h_w_component
  let sc' : sieve_parameter_context :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := (sc.T ^ r)⁻¹, τ := sc.τ, G := (g.β * sc.T) ^ k, lo := sc.lo,
      Y := sc.Y, scaled_component_has := sc.scaled_component_has, n_at_least_one := sc.n_at_least_one, log_bound_34 := sc.log_bound_34, sc_T_lower_bound := sc.sc_T_lower_bound,
      t_upper_bound := h_iterate_le, chain_edge_lengths_positive := inv_pos.2 (pow_pos valuation_subring_integral r), linear_log_cubic_bound := h_inv_t_le_one, tau_positive_2 := sc.tau_positive_2, tau_le_bound_2 := hτ',
      scale_bound := h_lambda_nonneg_2 }
  have h_card_bound_14 : ∀ j, j ≤ c₀ + c_prime → approx_condition_D j sc' g S z := fun j hj =>
    { beta_T_bounds := ⟨⟨inv_anti₀ (pow_pos valuation_subring_integral j) (pow_le_pow_right₀ analytic_approx (by omega)), term_dkpmwk⟩,
        (integral_section_main.property_downward_in_c hW analytic_approx (by omega) : integral_section_main j sc g sc.T)⟩
      h_z_lower_bound := h_z_lower, kappa_z_bound := h_witness_3, s_bound_t := (pow_le_pow_right₀ hS1 (by omega)).trans hST, n_le_two_en := hnz,
      log_bound_34 := log_height_bound_9, lower_monotone_in_level := k_subset_s, exp_neg_keta_le_three_pow := exp_nilpotent_intertiner, eta_bound_7 := hη,
      threshold_bound_5 := pow_le_pow_right₀ hX1 (by omega) }
  have hθ : ∀ l : Fin L, (0 : ℝ) ≤ (((l : ℕ) : ℝ) + 1) / L := fun l => by positivity
  have h_pos_zero_two : ∀ α (l : Fin L),
      decreasing_truncated_sequence_prop sc.n (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).iterative_join ∧
      g.consistent_weighting (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).iterative_join ∧
      ∀ m μ, (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).iterative_join m μ ≤ 1 := fun α l =>
    threshold_properties (J α).iterative_join (h_extra_hypothesis_4.tiles α) (hθ l)
  have hWr : integral_section_main cF sc' g (sc.T ^ r) := by
    have hXm : (g.β * sc.T ^ r) ^ cF ≤ (g.β * sc.T) ^ c' := h_det_unit.trans (pow_le_pow_right₀ hX1 (by omega))
    refine ⟨zero_locus_subset.trans (le_self_pow₀ analytic_approx (by omega)), h_wy_decomp.trans (le_self_pow₀ analytic_approx (by omega)), h_mem_filter.trans h_decomp_13,
      hXm.trans id_decomposition, hXm.trans h_w_component, h_w_decomp, fun P hP => ?_, hWY⟩
    obtain ⟨hl, hr'⟩ := h_remaining_8 P hP
    refine ⟨hl, hr'.trans ?_⟩
    have : (sc.T ^ c')⁻¹ ≤ ((sc.T ^ r) ^ cF)⁻¹ := inv_anti₀ (pow_pos (pow_pos valuation_subring_integral r) cF) h_mem_filter
    gcongr
  have h_mul_le_succ : ∀ α (l : Fin L),
      Nonempty (w.field_sieve_data sc' (q α) (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).iterative_join) := by
    intro α l
    have obtain_result_2 : sc.τ ≤ ((sc.T ^ r) ^ cF)⁻¹ := by
      have he1 : sc.e ≤ 1 := sc.linear_log_cubic_bound.trans (by rw [div_le_one valuation_subring_integral]; exact analytic_approx)
      have hx : sc.e / sc.T ≤ sc.e := div_le_self sc.chain_edge_lengths_positive.le analytic_approx
      refine sc.tau_le_bound_2.trans ((pow_le_of_le_one (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le) (hx.trans he1) (by norm_num)).trans
        (hx.trans (h_ramification_tower.trans (inv_anti₀ (pow_pos (pow_pos valuation_subring_integral r) cF) h_mem_filter))))
    have zero_character_bounded_denominator : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos _)
    exact h_main_hypothesis_4 w sc' g (sc.T ^ r) (le_self_pow₀ analytic_approx (by omega)) le_rfl hWr
      (h_det_unit.trans (pow_le_pow_right₀ hX1 (by omega))) obtain_result_2 term_dkpmwk _ (q α) (h_pos_zero_two α l).1 (h_pos_zero_two α l).2.1 (h_pos_zero_two α l).2.2
      ((mul_le_mul_of_nonneg_left (h_det_unit.trans (pow_le_pow_right₀ hX1 (by omega))) (pow_nonneg (by linarith) _)).trans
        (h_extra_hypothesis_4.prime_power_norm_lower_bound α))
      ((Real.log_le_iff_le_exp zero_character_bounded_denominator).1 (J α).log_q_le_t)
  let h_j_in_adjoin : ∀ α (l : Fin L), w.field_sieve_data sc' (q α) (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).iterative_join :=
    fun α l => (h_mul_le_succ α l).some
  have hee' : (sc.T ^ r)⁻¹ ≤ 60 * (L : ℝ) * (sc.T ^ r)⁻¹ :=
    le_mul_of_one_le_left (inv_nonneg.2 (pow_nonneg valuation_subring_integral.le r)) (by linarith)
  have h_pos_product : 0 < 60 * (L : ℝ) * (sc.T ^ r)⁻¹ := mul_pos (by linarith) (inv_pos.2 (pow_pos valuation_subring_integral r))
  have h_sixty_l_bound : 60 * (L : ℝ) * (sc.T ^ r)⁻¹ ≤ 1 / sc.T := by
    have h3 : 60 * (L : ℝ) * sc.T ≤ sc.T ^ r := by
      calc 60 * (L : ℝ) * sc.T ≤ 60 * sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) valuation_subring_integral.le
        _ ≤ sc.T * sc.T * sc.T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) valuation_subring_integral.le) valuation_subring_integral.le
        _ = sc.T ^ 3 := by ring
        _ ≤ sc.T ^ r := pow_le_pow_right₀ analytic_approx (by omega)
    rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos valuation_subring_integral r) valuation_subring_integral]
    linarith
  have h_tau_in_s : sc.τ ≤ (60 * (L : ℝ) * (sc.T ^ r)⁻¹ / sc.T) ^ 4 :=
    sc.tau_le_bound_2.trans (pow_le_pow_left₀ (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le)
      (div_le_div_of_nonneg_right (hee.trans hee') valuation_subring_integral.le) 4)
  have h_log_bound_37 : (max sc.G ((g.β * sc.T) ^ (k + r + 3)) / (60 * (L : ℝ) * (sc.T ^ r)⁻¹)) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * sc.T) ^ (k + r + 3)) with h | h
    · rw [max_eq_right h]
      calc _ ≤ ((g.β * sc.T) ^ (k + r + 3) / (sc.T ^ r)⁻¹) ^ 20 :=
            pow_le_pow_left₀ (div_nonneg (pow_nonneg h_log_height_nonneg_4.le _) h_pos_product.le)
              (div_le_div_of_nonneg_left (pow_nonneg h_log_height_nonneg_4.le _) (inv_pos.2 (pow_pos valuation_subring_integral r)) hee') 20
        _ ≤ ((g.β * sc.T) ^ (k + r + 3) * (g.β * sc.T) ^ r) ^ 20 := by
            rw [div_inv_eq_mul]
            exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg h_log_height_nonneg_4.le _) (pow_nonneg valuation_subring_integral.le _))
              (mul_le_mul_of_nonneg_left (mul_support_subset r) (pow_nonneg h_log_height_nonneg_4.le _)) 20
        _ = (g.β * sc.T) ^ (20 * (k + 2 * r + 3)) := by ring
        _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
        _ ≤ sc.ω.Λ := h_w_component
    · rw [max_eq_left h]
      have h_min_spec : 0 ≤ sc.G := by linarith [sc.t_upper_bound]
      exact (pow_le_pow_left₀ (div_nonneg h_min_spec h_pos_product.le)
        (div_le_div_of_nonneg_left h_min_spec sc.chain_edge_lengths_positive (hee.trans hee')) 20).trans sc.scale_bound
  let scale_params_def : sieve_parameter_context :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := 60 * (L : ℝ) * (sc.T ^ r)⁻¹, τ := sc.τ,
      G := max sc.G ((g.β * sc.T) ^ (k + r + 3)), lo := sc.lo, Y := sc.Y, scaled_component_has := sc.scaled_component_has,
      n_at_least_one := sc.n_at_least_one, log_bound_34 := sc.log_bound_34, sc_T_lower_bound := sc.sc_T_lower_bound, t_upper_bound := sc.t_upper_bound.trans (le_max_left _ _),
      chain_edge_lengths_positive := h_pos_product, linear_log_cubic_bound := h_sixty_l_bound, tau_positive_2 := sc.tau_positive_2, tau_le_bound_2 := h_tau_in_s, scale_bound := h_log_bound_37 }
  have approx_exists : ∀ α, ∃ J' : w.field_sieve_data scale_params_def (q α) (a α), J'.Y = (J α).Y := fun α =>
    main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w (J α) (sc' := scale_params_def) rfl rfl rfl rfl le_rfl (hee.trans hee') (le_max_left _ _) le_rfl
      (J α).hat
  choose is_symm_matrix h_smooth_perturbation using approx_exists
  have h_sum_bound_35 : ∀ α m μ, ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).iterative_join m μ ≤ 1 := by
    intro α m μ
    calc _ ≤ ∑ l ∈ (Finset.univ : Finset (Fin L)), (L : ℝ≥0)⁻¹ * 1 :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ((h_pos_zero_two α l).2.2 m μ) (by positivity)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_inv_cancel₀ l_nonzero_on_ball]
  have h_log_nonneg_57 : Real.log ((g.β * sc.T) ^ k / (sc.T ^ r)⁻¹) ≤ sc.T := by
    rw [div_inv_eq_mul]
    have h1 : (g.β * sc.T) ^ k * sc.T ^ r ≤ sc.Y := calc
      _ ≤ (g.β * sc.T) ^ k * (g.β * sc.T) ^ r := mul_le_mul_of_nonneg_left (mul_support_subset r) (pow_nonneg h_log_height_nonneg_4.le k)
      _ = (g.β * sc.T) ^ (k + r) := by ring
      _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
      _ ≤ sc.lo := id_decomposition
      _ ≤ sc.Y := h_lo_bounded
    exact (Real.log_le_log (mul_pos (pow_pos h_log_height_nonneg_4 k) (pow_pos valuation_subring_integral r)) h1).trans h_log_y_eq
  have h_log_height_4 : 10 ^ 5 * (L : ℝ) ^ 2 * sc.T * (g.β * sc.T) ^ k ≤ max sc.G ((g.β * sc.T) ^ (k + r + 3)) := by
    refine le_trans ?_ (le_max_right _ _)
    have h4 : 10 ^ 5 * (L : ℝ) ^ 2 * sc.T ≤ sc.T ^ 4 := by
      have h_log_height_eq : (L : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ l_pos.le h_le_smul_symm 2
      calc 10 ^ 5 * (L : ℝ) ^ 2 * sc.T ≤ 10 ^ 5 * sc.T ^ 2 * sc.T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_log_height_eq (by norm_num)) valuation_subring_integral.le
        _ = 10 ^ 5 * sc.T ^ 3 := by ring
        _ ≤ sc.T * sc.T ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg valuation_subring_integral.le 3)
        _ = sc.T ^ 4 := by ring
    calc 10 ^ 5 * (L : ℝ) ^ 2 * sc.T * (g.β * sc.T) ^ k ≤ sc.T ^ 4 * (g.β * sc.T) ^ k :=
          mul_le_mul_of_nonneg_right h4 (pow_nonneg h_log_height_nonneg_4.le k)
      _ ≤ (g.β * sc.T) ^ (r + 3) * (g.β * sc.T) ^ k :=
          mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ analytic_approx (by omega)).trans (mul_support_subset _)) (pow_nonneg h_log_height_nonneg_4.le k)
      _ = (g.β * sc.T) ^ (k + r + 3) := by ring
  have formally_smooth : ∀ α, ∃ F : w.field_sieve_data scale_params_def (q α) (fun m μ => ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).iterative_join m μ),
      ∀ V, F.Y V = span_of_finset_pairwise Finset.univ fun l => (L : ℝ≥0)⁻¹ • (h_j_in_adjoin α l).Y V := by
    intro α
    exact main_construction_data_additive_combinatorics_sieve.existence_of_combined_jacobian_sc w (sc := scale_params_def) (Finset.univ : Finset (Fin L)) (N := L) (by simp) h_one_le_l_2
      (fun l => (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).iterative_join) (fun _ => (L : ℝ≥0)⁻¹)
      (fun l => (h_j_in_adjoin α l).toapproximation_structure_field_sieve_construction) (inv_pos.2 (pow_pos valuation_subring_integral r)).le (fun l _ => (h_pos_zero_two α l).1)
      (fun l _ => (h_j_in_adjoin α l).supp) (fun _ _ => inv_le_one_of_one_le₀ (by exact_mod_cast h_one_le_l_2))
      (h_sum_bound_35 α) (inv_pos.2 (pow_pos valuation_subring_integral r))
      (by
        show (L : ℝ) * (sc.T ^ r)⁻¹ + 60 * (L : ℝ) * (sc.T ^ r)⁻¹ / 2 ≤ 60 * (L : ℝ) * (sc.T ^ r)⁻¹
        have : 0 ≤ (L : ℝ) * (sc.T ^ r)⁻¹ := mul_nonneg l_pos.le (inv_nonneg.2 (pow_nonneg valuation_subring_integral.le r))
        linarith)
      le_rfl (one_le_pow₀ hX1) h_log_nonneg_57 (h_le_smul_symm.trans (by show sc.T ≤ Real.exp sc.T; linarith [Real.add_one_le_exp sc.T])) h_log_height_4
      (J α).hat (J α).log_q_le_t
  choose F hF using formally_smooth
  have h_consistent_weight : ∀ α, g.consistent_weighting (fun m μ => ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).iterative_join m μ) := fun α =>
    linear_combination_simple_functions Finset.univ (fun _ => (L : ℝ≥0)⁻¹) fun l => (h_pos_zero_two α l).2.1
  have hδ : ∀ α m μ, |((a α m μ : ℝ≥0) : ℝ) - ((∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).iterative_join m μ : ℝ≥0) : ℝ)| ≤ (L : ℝ)⁻¹ := by
    intro α m μ
    have hx0 : (0 : ℝ) ≤ (a α m μ : ℝ) := NNReal.coe_nonneg _
    have hx1 : (a α m μ : ℝ) ≤ 1 := by exact_mod_cast (J α).le_one m μ
    obtain ⟨h1, h2⟩ := riemann_sum_approximates_x h_one_le_l_2 hx0 hx1
    rw [Finset.sum_range] at h1 h2
    have scaled_eval_bound_2 : ((∑ l ∈ (Finset.univ : Finset (Fin L)),
        (L : ℝ≥0)⁻¹ * (make_threshold_structure g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).iterative_join m μ : ℝ≥0) : ℝ) =
        (L : ℝ)⁻¹ * ∑ l : Fin L, (if (((l : ℕ) : ℝ) + 1) / L < (a α m μ : ℝ) then (1 : ℝ) else 0) := by
      push_cast
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [threshold_is_indicator (J α).iterative_join (h_extra_hypothesis_4.tiles α) (hθ l)]
      split_ifs <;> simp
    rw [scaled_eval_bound_2, abs_sub_le_iff]
    constructor <;> linarith
  have sc_mul_gk_le_s : (sc.n : ℝ) * g.K * g.η ≤ S := by
    have coordinate_satisfies_H : (1 : ℝ) ≤ z := by linarith
    have norm_nonneg_z : (0 : ℝ) < z := by linarith
    have z_decomposition : z * (z ^ 3)⁻¹ ≤ 1 :=
      (mul_inv_le_iff₀ (pow_pos norm_nonneg_z 3)).2 (by rw [one_mul]; exact le_self_pow₀ coordinate_satisfies_H (by norm_num))
    calc (sc.n : ℝ) * g.K * g.η ≤ z * S * (z ^ 3)⁻¹ :=
          mul_le_mul (mul_le_mul hnz k_subset_s (Nat.cast_nonneg _) norm_nonneg_z.le) hη g.h_eta_pos_4.le (mul_nonneg norm_nonneg_z.le hS0.le)
      _ = S * (z * (z ^ 3)⁻¹) := by ring
      _ ≤ S * 1 := mul_le_mul_of_nonneg_left z_decomposition hS0.le
      _ = S := mul_one S
  have hA : (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 ≤ (S ^ 13)⁻¹ := by
    have h_cost_bound : ((L : ℝ)⁻¹) ^ 2 ≤ (S ^ 14)⁻¹ := by
      calc ((L : ℝ)⁻¹) ^ 2 ≤ ((S ^ 7)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.2 l_pos.le) (inv_anti₀ (pow_pos hS0 7) complexification_tensor_lift) 2
        _ = (S ^ 14)⁻¹ := by rw [inv_pow, ← pow_mul]
    calc (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 ≤ S * (S ^ 14)⁻¹ :=
          mul_le_mul sc_mul_gk_le_s h_cost_bound (sq_nonneg _) hS0.le
      _ = (S ^ 13)⁻¹ := by
          rw [show (S ^ 14 : ℝ) = S * S ^ 13 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ hS0.ne', one_mul]
  have hB : 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T ≤ (S ^ 13)⁻¹ := by
    have s_pow_20_pos : 48000 * S ^ 20 ≤ sc.T := by
      have h3 : (48000 : ℝ) ≤ S ^ 3 := by
        have h' : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
        norm_num at h'
        linarith
      calc 48000 * S ^ 20 ≤ S ^ 3 * S ^ 20 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hS0.le _)
        _ = S ^ 23 := by ring
        _ ≤ sc.T := pow_le_sc_t 23 (by omega)
    have h_symplectic_invariance : sc.T ^ 2 ≤ sc.T ^ r := pow_le_pow_right₀ analytic_approx (by omega)
    have term_nairsn : (S ^ 13)⁻¹ * S ^ 13 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hS0.ne')
    have hSn : 0 ≤ (S ^ 13)⁻¹ := inv_nonneg.2 (pow_nonneg hS0.le _)
    rw [show 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T = 24000 * L * sc.T / sc.T ^ r by ring,
      div_le_iff₀ (pow_pos valuation_subring_integral r)]
    calc 24000 * (L : ℝ) * sc.T ≤ 24000 * (2 * S ^ 7) * sc.T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (by norm_num)) valuation_subring_integral.le
      _ = (S ^ 13)⁻¹ * (48000 * S ^ 20 * sc.T) := by linear_combination (-(48000 * S ^ 7 * sc.T)) * term_nairsn
      _ ≤ (S ^ 13)⁻¹ * (sc.T * sc.T) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s_pow_20_pos valuation_subring_integral.le) hSn
      _ = (S ^ 13)⁻¹ * sc.T ^ 2 := by ring
      _ ≤ (S ^ 13)⁻¹ * sc.T ^ r := mul_le_mul_of_nonneg_left h_symplectic_invariance hSn
  refine ⟨sc', rfl, rfl, rfl, h_card_bound_14 c₀ (by omega), h_card_bound_14 c_prime (by omega), h_j_in_adjoin, fun X hX => ?_⟩
  have h_build_mf_eq : w.build_mf_from_j_x N J X = w.build_mf_from_j_x N is_symm_matrix X := by
    simp only [main_construction_data_additive_combinatorics_sieve.build_mf_from_j_x, main_construction_data_additive_combinatorics_sieve.multi_sieve_apply, h_smooth_perturbation]
  have hreg := linear_combination_of w N L F h_j_in_adjoin (L : ℝ≥0)⁻¹ (fun α V => hF α V) X hX
  rw [h_build_mf_eq, ← hreg]
  have log_height_bound : ∀ ceil_t_pow : σ × Fin N, dist ((is_symm_matrix ceil_t_pow.1).Y (X ceil_t_pow)) ((F ceil_t_pow.1).Y (X ceil_t_pow)) ^ 2 ≤ 2 * (S ^ 13)⁻¹ := by
    intro ceil_t_pow
    have four_k_eq : uniform_random_variable (X ceil_t_pow) := (indep_pi_iff.mp hX).1 ceil_t_pow
    have h1 := squared_distance_of_two_sieve_outputs w (is_symm_matrix ceil_t_pow.1) (F ceil_t_pow.1) four_k_eq
    have h2 := summed_bilinear_integral_difference_bound (n := sc.n) (simple_function_measurable (h_extra_hypothesis_4.tiles ceil_t_pow.1))
      (simple_function_measurable (h_consistent_weight ceil_t_pow.1)) (h_extra_hypothesis_4.tiles ceil_t_pow.1) (h_consistent_weight ceil_t_pow.1) (J ceil_t_pow.1).le_one
      (h_sum_bound_35 ceil_t_pow.1) (hδ ceil_t_pow.1)
    calc _ ≤ _ := h1
      _ ≤ (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 + 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T :=
          add_le_add h2 le_rfl
      _ ≤ (S ^ 13)⁻¹ + (S ^ 13)⁻¹ := add_le_add hA hB
      _ = 2 * (S ^ 13)⁻¹ := by ring
  have hsq : dist (w.build_mf_from_j_x N is_symm_matrix X) (w.build_mf_from_j_x N F X) ^ 2 ≤ Fintype.card σ * N * (2 * (S ^ 13)⁻¹) := by
    rw [dist_squared_as_sum_of_squares w N is_symm_matrix F X hX]
    calc _ ≤ ∑ sum_log_height_bound : σ × Fin N, 2 * (S ^ 13)⁻¹ := Finset.sum_le_sum fun ceil_t_pow _ => log_height_bound ceil_t_pow
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have h_iter_le : 2 * (S ^ 13)⁻¹ ≤ (S ^ 12)⁻¹ := by
    have h2 : 2 * S⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hS0]
      linarith
    calc 2 * (S ^ 13)⁻¹ = (S ^ 12)⁻¹ * (2 * S⁻¹) := by
          rw [show (S ^ 13 : ℝ) = S ^ 12 * S by ring, mul_inv]
          ring
      _ ≤ (S ^ 12)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (pow_nonneg hS0.le _))
      _ = (S ^ 12)⁻¹ := mul_one _
  have r_nonneg : 0 ≤ Real.sqrt (Fintype.card σ * N) / S ^ 6 := div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hS0.le _)
  refine (pow_le_pow_iff_left₀ dist_nonneg r_nonneg (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
  rw [div_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ _ := hsq
    _ ≤ Fintype.card σ * N * (S ^ 12)⁻¹ := mul_le_mul_of_nonneg_left h_iter_le (by positivity)
    _ = _ := by rw [div_eq_mul_inv, ← pow_mul]

end spectral_character_approximation.entropy_partition_approximation

end
