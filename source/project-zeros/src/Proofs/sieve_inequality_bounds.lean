module
public import Proofs.sieve_equidistribution_estimate
public import Proofs.equidistribution_height_bound
public import Proofs.entropy_mutual_info_bounds
public import Proofs.entropy_distance_bounds_2
public import Proofs.valuation_ordering_property
public import Proofs.weighted_integral_cone
public import Proofs.backward_recurrence
public import Proofs.additive_combinatorics_sieve_4
public import Proofs.rational_approximation_construction
public import Proofs.cone_approximation_bound
public import Proofs.cone_cross_entropy_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.sieve_inequality_bounds
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

open spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.zmod_equidistribution_main.entropy_distance_bounds in
set_option maxHeartbeats 800000 in
private theorem large_sieve_inequality_sieve_inequality_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {σ : Type} [Fintype σ]
    [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (log_q_bound_2 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (Q α) (a α))
    (c : σ → ℝ≥0) (h_aeval_eq_submodule : ∀ α, c α ≤ 1) {S : ℝ} (hS : ∑ α, Real.log (Q α) ≤ S) :
    valuation_ordering_property (approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul (c α) (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) S 8 (zmod_equidistribution_main.sieve_decay_power sc 1 * √(Fintype.card σ)) := by
  classical
  intro X X' hX hX' τ g_nonzero_tau hτ1 hpr
  have transition_matrix_existence : 0 ≤ sqrt_three_tau_power_plus_tau_h τ S := Real.sqrt_nonneg _
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_t_pos_2 : 0 < sc.T := by linarith
  have h_kronecker : 0 ≤ sieve_decay_power sc 1 := Real.rpow_nonneg h_t_pos_2.le _
  show dist (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y fun o => X o α)
    (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y fun o => X' o α) ≤ sieve_decay_power sc 1 * √(Fintype.card σ) + 8 * sqrt_three_tau_power_plus_tau_h τ S
  rcases isEmpty_or_nonempty σ with h_sigma_6 | nonunit_preservation
  · have h_sum_elim_eq : (fun α => c α • (J α).Y fun o => X o α) = fun α => c α • (J α).Y fun o => X' o α :=
      funext fun α => isEmptyElim α
    rw [h_sum_elim_eq, dist_self]; positivity
  obtain ⟨N, card_def_x⟩ : ∃ N : ℕ, N = Fintype.card σ := ⟨_, rfl⟩
  rw [← card_def_x] at hσ ⊢
  have h_pos_n : 0 < N := card_def_x ▸ Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_pos_n
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 / 100 := sc.epsilon_le_one_over_hundred
  have hG : 100 ≤ sc.G := h_sc_lower_bound.trans sc.t_upper_bound
  have eval_sum_result := auxiliary_scalar_inequalities.T_pow_one_thousandth_le_T hT
  have h_rpow_nonneg_10 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg h_t_pos_2.le _
  have h_meet_step : (N : ℝ) ≤ sc.T := by linarith
  have three_n_le_gn : 10 * (N : ℝ) ≤ sc.G := by linarith [sc.t_upper_bound]
  have tau_norm_pos := sc.tau_positive_2
  have h_scaling_factor := auxiliary_scalar_inequalities.tau_T_cubed_le_e_fourth (sc := sc)
  have implies_chain_step : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have reindexed_eq_t : sc.τ * sc.T ≤ sc.e ^ 4 := le_trans (mul_le_mul_of_nonneg_left implies_chain_step tau_norm_pos.le) h_scaling_factor
  have h_component_weight_3 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he0.le (by linarith)
  have h_tendsto_5 : sc.τ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ sc.T) tau_norm_pos.le
    linarith
  have tail_sum_lower_bound := auxiliary_scalar_inequalities.T_e_product_bound_by_auxiliary hT
  have weight_product_bound : sieve_decay_power sc 1 ≤ 1 := by
    unfold sieve_decay_power; exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h_mul_le : (N : ℝ) * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right h_meet_step he0.le
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by linarith
  have proper_analytic_action_4 : ∀ α, uniform_random_variable fun o => X o α := fun α => independent_projection_additive_combinatorics_sieve (X := fun α o => X o α) hX α
  have proper_analytic_action_11 : ∀ α, uniform_random_variable fun o => X' o α := fun α => independent_projection_additive_combinatorics_sieve (X := fun α o => X' o α) hX' α
  have hΛ := log_bound_le_lambda hG he0 he1 hN1 three_n_le_gn sc.scale_bound
  obtain ⟨hA, hC⟩ := w.approximate_linear_combination_bound Finset.univ (N := N) (card_def_x ▸ le_rfl) h_pos_n
    (fun α => (J α).Y fun o => X o α) c sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e)
    (e₁ := sc.e / 4) (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (proper_analytic_action_4 α))
    (fun α _ => (J α).approx _ (proper_analytic_action_4 α)) (fun α _ => h_aeval_eq_submodule α) (by linarith) (by linarith) he0 (by linarith)
    (by positivity) rfl hΛ
  obtain ⟨hA', hC'⟩ := w.approximate_linear_combination_bound Finset.univ (N := N) (card_def_x ▸ le_rfl) h_pos_n
    (fun α => (J α).Y fun o => X' o α) c sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e)
    (e₁ := sc.e / 4) (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (proper_analytic_action_11 α))
    (fun α _ => (J α).approx _ (proper_analytic_action_11 α)) (fun α _ => h_aeval_eq_submodule α) (by linarith) (by linarith) he0 (by linarith)
    (by positivity) rfl hΛ
  have hM := prime_weight_structure.weight_condition_finset_sum sc.ω Finset.univ (fun _ => sc.e) _ fun α _ => (J α).names _ (proper_analytic_action_4 α)
  have hM' := prime_weight_structure.weight_condition_finset_sum sc.ω Finset.univ (fun _ => sc.e) _ fun α _ => (J α).names _ (proper_analytic_action_11 α)
  obtain ⟨β, h_degree_bound_27⟩ : ∃ β : product_finite_type → Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))),
      β = fun o => if X o = X' o then none else some (X o, X' o) := ⟨_, rfl⟩
  have hβ : Loc β := by
    rw [h_degree_bound_27]
    exact (hX.1.shifted_pair hX'.1).comp fun x : (∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)) =>
      if x.1 = x.2 then none else some (x.1, x.2)
  have sqrt_h_bound : √(H β) ≤ 2 * sqrt_three_tau_power_plus_tau_h τ S := by
    rw [h_degree_bound_27]; exact entropy_of_pair_bound hX.1 hX'.1 g_nonzero_tau hτ1 hpr hS
  have h_intro_56 : sc.ω.weight_exception_sum_bound (((∑ _α : σ, sc.e) + sc.e / 4) + ((∑ _α : σ, sc.e) + sc.e / 4))
      fun P => dist (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y fun o => X o α))
        (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y fun o => X' o α)) ≤
        2 * (20 * N * sc.e + sc.e / 4) + 2 * (N * sc.e) + 4 * (2 * sqrt_three_tau_power_plus_tau_h τ S + 2 * sc.e) := by
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω hM hC)
      (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω hM' hC')) le_rfl ?_
    rintro P hP ⟨⟨hn, hc⟩, ⟨hn', hc'⟩⟩
    have h_card_bound_8 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have zero_character_bounded_denominator : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have h_find_spec : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * Q α / 10 := fun α => by
      have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_diag _
      have h2 := (J α).hat
      linarith
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
      have h' : ((P : ℕ) : ℝ) ^ sc.n ≤ Q α := by nlinarith [h_find_spec α, zero_character_bounded_denominator α]
      exact_mod_cast h'
    have h_remaining_27 : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (Q α : ℝ) ≤ sc.τ / 10 := fun α => by
      rw [div_le_iff₀ (zero_character_bounded_denominator α)]; push_cast; nlinarith [h_find_spec α]
    obtain ⟨E, trunc_error_bound, h_coord_pair⟩ := independent_mod_reduction (X := fun α o => X o α) hX (m := (P : ℕ) ^ sc.n) hm
    obtain ⟨E', proper_analytic_data_20, h_map_embedding_2⟩ := independent_mod_reduction (X := fun α o => X' o α) hX' (m := (P : ℕ) ^ sc.n) hm
    have root_field_bound : ∀ α, probability_x (fun o => E α o ≠ slice_by_fixed_q _ (lift_vec_to_O fun o => X o α) o) ≤ sc.τ / 10 :=
      fun α => (h_coord_pair α).trans (h_remaining_27 α)
    have reduction_mismatch_prob : ∀ α, probability_x (fun o => E' α o ≠ slice_by_fixed_q _ (lift_vec_to_O fun o => X' o α) o) ≤ sc.τ / 10 :=
      fun α => (h_map_embedding_2 α).trans (h_remaining_27 α)
    have h3 : dist (span_of_finset_pairwise Finset.univ fun α => c α • w.A.field_map P ((J α).Y fun o => X o α))
        (span_of_finset_pairwise Finset.univ fun α => c α • w.parallel_set P sc.n (a α) (E α)) ≤ N * sc.e := by
      calc _ ≤ ∑ α ∈ Finset.univ, dist (c α • w.A.field_map P ((J α).Y fun o => X o α)) (c α • w.parallel_set P sc.n (a α) (E α)) :=
            dist_weighted_avg_le_sum_dist _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            rw [normed_smul_metric_space.dist_smul_nnreal]
            exact (mul_le_of_le_one_left dist_nonneg (h_aeval_eq_submodule α)).trans
              (hn α (Finset.mem_univ α) (E α) ⟨independent_projection_additive_combinatorics_sieve trunc_error_bound α, (root_field_bound α).trans (by linarith)⟩)
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_def_x]
    have h_g3_fixed : dist (span_of_finset_pairwise Finset.univ fun α => c α • w.A.field_map P ((J α).Y fun o => X' o α))
        (span_of_finset_pairwise Finset.univ fun α => c α • w.parallel_set P sc.n (a α) (E' α)) ≤ N * sc.e := by
      calc _ ≤ ∑ α ∈ Finset.univ, dist (c α • w.A.field_map P ((J α).Y fun o => X' o α)) (c α • w.parallel_set P sc.n (a α) (E' α)) :=
            dist_weighted_avg_le_sum_dist _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            rw [normed_smul_metric_space.dist_smul_nnreal]
            exact (mul_le_of_le_one_left dist_nonneg (h_aeval_eq_submodule α)).trans
              (hn' α (Finset.mem_univ α) (E' α) ⟨independent_projection_additive_combinatorics_sieve proper_analytic_data_20 α, (reduction_mismatch_prob α).trans (by linarith)⟩)
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_def_x]
    obtain ⟨f, hf⟩ : ∃ f : Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))) → (σ → ZMod ((P : ℕ) ^ sc.n)),
        f = fun c => c.elim 0 fun x α => (((x.1 α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) -
          (((x.2 α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have h_log_height_bound_7 : ∀ o, (∀ α, E α o = slice_by_fixed_q ((P : ℕ) ^ sc.n) (lift_vec_to_O fun o => X o α) o) →
        (∀ α, E' α o = slice_by_fixed_q ((P : ℕ) ^ sc.n) (lift_vec_to_O fun o => X' o α) o) → ((fun α => E α o) - fun α => E' α o) = f (β o) := by
      intro o h1 h2
      funext α
      simp only [Pi.sub_apply, h1 α, h2 α, h_degree_bound_27, hf]
      split_ifs with h
      · simp [slice_by_fixed_q, lift_vec_to_O, h]
      · simp [slice_by_fixed_q, lift_vec_to_O]
    have hπ : probability_x (fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)) ≤ N * (sc.τ / 5) := by
      calc _ ≤ probability_x fun o => ∃ α ∈ (Finset.univ : Finset σ),
              E α o ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (lift_vec_to_O fun o => X o α) o ∨ E' α o ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (lift_vec_to_O fun o => X' o α) o :=
            modular_update_probability.entropy_monotone_in_event fun o ho => by
              by_contra hcon
              push Not at hcon
              exact ho (h_log_height_bound_7 o (fun α => (hcon α (Finset.mem_univ α)).1)
                fun α => (hcon α (Finset.mem_univ α)).2)
        _ ≤ ∑ α ∈ (Finset.univ : Finset σ), probability_x fun o =>
              E α o ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (lift_vec_to_O fun o => X o α) o ∨ E' α o ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (lift_vec_to_O fun o => X' o α) o :=
            additive_combinatorics_sieve.outer_measure_subadditivity_finite_independence_outer_measure _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), (sc.τ / 10 + sc.τ / 10) := Finset.sum_le_sum fun α _ =>
            (modular_update_probability.measure_subadditivity_union fun o h1 h2 h3 => h3.elim h1 h2).trans (add_le_add (root_field_bound α) (reduction_mismatch_prob α))
        _ = N * (sc.τ / 5) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_def_x]; ring
    have hD : Loc fun o => (fun α => E α o) - fun α => E' α o :=
      (trunc_error_bound.1.shifted_pair proper_analytic_data_20.1).comp fun x : (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) => x.1 - x.2
    have h_p_divides := entropy_bound_via_disagreement hD hβ f
    have pi_ne_zero_2 := independent_family_measure.nonneg_modular_update_probability fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_remaining_assumption : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (sc.scaled_component_has P hP).2) (Nat.cast_nonneg _)).trans sc.log_bound_34
    have h_log_nonneg_59 : 0 ≤ (sc.n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    have hcard : Real.log (Fintype.card (σ → ZMod ((P : ℕ) ^ sc.n))) = N * (sc.n * Real.log P) := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow, card_def_x]
    have h_valuation_eq_4 : N * (sc.τ / 5) ≤ sc.e ^ 4 := by
      have := mul_le_mul_of_nonneg_right h_meet_step tau_norm_pos.le
      have : 0 ≤ sc.e ^ 4 := by positivity
      linarith
    have proj_complement_in_span : (probability_x fun o => ((fun α => E α o) - fun α => E' α o) ≠ f (β o)) *
        Real.log (Fintype.card (σ → ZMod ((P : ℕ) ^ sc.n))) ≤ sc.e ^ 4 := by
      rw [hcard]
      have h1 : (N : ℝ) * (sc.n * Real.log P) ≤ N * sc.T := mul_le_mul_of_nonneg_left h_remaining_assumption (by positivity)
      have h2 := mul_le_mul hπ h1 (by positivity) (by positivity)
      have h3 : N * (sc.τ / 5) * (N * sc.T) ≤ sc.τ * sc.T ^ 3 := by
        have hNN : (N : ℝ) * N ≤ sc.T * sc.T := mul_le_mul h_meet_step h_meet_step (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_left hNN (by positivity : 0 ≤ sc.τ * sc.T)
        have e1 : (N : ℝ) * (sc.τ / 5) * (N * sc.T) = sc.τ * sc.T * (N * N) / 5 := by ring
        have e2 : sc.τ * sc.T ^ 3 = sc.τ * sc.T * (sc.T * sc.T) := by ring
        have : 0 ≤ sc.τ * sc.T * (N * N) := by positivity
        rw [e1, e2]; linarith
      linarith
    have h_j_bound_2 := auxiliary_scalar_inequalities.bin_entropy_pi_plus_pi_L_bound (sc := sc) pi_ne_zero_2 (hπ.trans h_valuation_eq_4) proj_complement_in_span
    have h_alg_indep_apply : 0 ≤ H β := entropy_nonneg_of_random_variable β
    have hsq : √(H fun o => (fun α => E α o) - fun α => E' α o) ≤ 2 * sqrt_three_tau_power_plus_tau_h τ S + 2 * sc.e := by
      calc √(H fun o => (fun α => E α o) - fun α => E' α o) ≤ √((√(H β) + 2 * sc.e) ^ 2) := by
            apply Real.sqrt_le_sqrt
            nlinarith [Real.sq_sqrt h_alg_indep_apply, Real.sqrt_nonneg (H β)]
        _ = √(H β) + 2 * sc.e := Real.sqrt_sq (by positivity)
        _ ≤ 2 * sqrt_three_tau_power_plus_tau_h τ S + 2 * sc.e := by linarith
    have hcone : ∀ F : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n), (uniform_random_variable fun o α => F α o) →
        (span_of_finset_pairwise Finset.univ fun α => c α • w.parallel_set P sc.n (a α) (F α)) =
          span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (fun m μ => c α * a α m μ) (F α) := fun F hF => by
      congr 1; funext α
      exact (w.scalar_mul_rational_approximation_construction P (J α).iterative_join (c α) (independent_projection_additive_combinatorics_sieve (X := F) hF α)).symm
    have infimum_related_value := dist_product_eval_bound_by_entropy (w := w) P h_card_bound_8 (a := fun α m μ => c α * a α m μ)
      (fun α => (J α).iterative_join.smul (c α)) (fun α m μ => mul_le_one' (h_aeval_eq_submodule α) ((J α).le_one m μ)) trunc_error_bound proper_analytic_data_20
    rw [← hcone E trunc_error_bound, ← hcone E' proper_analytic_data_20] at infimum_related_value
    rw [dist_comm] at h_g3_fixed hc'
    have t1 := dist_triangle4 (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y fun o => X o α))
      (span_of_finset_pairwise Finset.univ fun α => c α • w.A.field_map P ((J α).Y fun o => X o α))
      (span_of_finset_pairwise Finset.univ fun α => c α • w.parallel_set P sc.n (a α) (E α))
      (span_of_finset_pairwise Finset.univ fun α => c α • w.parallel_set P sc.n (a α) (E' α))
    have t2 := dist_triangle4 (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y fun o => X o α))
      (span_of_finset_pairwise Finset.univ fun α => c α • w.parallel_set P sc.n (a α) (E' α))
      (span_of_finset_pairwise Finset.univ fun α => c α • w.A.field_map P ((J α).Y fun o => X' o α))
      (w.A.field_map P (span_of_finset_pairwise Finset.univ fun α => c α • (J α).Y fun o => X' o α))
    linarith
  have hsum : ∑ _α : σ, sc.e = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_def_x]
  have d_pow_d_pos := auxiliary_scalar_inequalities.log_expression_squared_le_Lambda hG he0 he1 hN1 three_n_le_gn sc.scale_bound
  have fraction_surj := fractional_bound_one_tenth hG he0 he1 hN1 three_n_le_gn sc.scale_bound d_pow_d_pos
  have det_diophantine : 2 * ((N : ℝ) * (sc.G + 2)) + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by linarith
  have hK : 0 < sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1)) := by positivity
  have key := w.dist_bound_via_covering hA hA' (by positivity : (0 : ℝ) < sc.e / 64) det_diophantine det_diophantine hK sc.ω h_intro_56
    (by rw [hsum]; linarith)
  have h_sqrt_eq : Real.sqrt (8 * (2 * ((N : ℝ) * (sc.G + 2)) + 1) *
      (sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1)))) = sc.e / 8 := by
    have hpos : (0 : ℝ) < 2 * (N * (sc.G + 2)) + 1 := by positivity
    rw [show 8 * (2 * ((N : ℝ) * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * ((N : ℝ) * (sc.G + 2)) + 1))) =
      (sc.e / 8) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [h_sqrt_eq] at key
  have sqrt_n_ge_one : 1 ≤ √(N : ℝ) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hN1
  have h_tail_le_scaled : sieve_decay_power sc 1 ≤ sieve_decay_power sc 1 * √(N : ℝ) := le_mul_of_one_le_right h_kronecker sqrt_n_ge_one
  have heN : sc.e ≤ N * sc.e := le_mul_of_one_le_left he0.le hN1
  linarith


theorem product_sieve_inequality {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}
    (ρ₀ : ℝ≥0) (hσ : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)] (pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (Q α) (g α)) {S : ℝ}
    (hS : ∑ α, Real.log (Q α) ≤ S) :
    valuation_ordering_property (sieve_equidistribution.scaled_zmod_module ρ₀ J) S (8 * (r + ρ₀)) ((r + ρ₀) * zmod_equidistribution_main.sieve_decay_power sc 1 * √(Fintype.card (Φ × Fin (r + 1)))) := by
  classical
  set K : ℝ≥0 := (r : ℝ≥0) + ρ₀ with hK
  have h_extend_scalars : ∀ α : Φ × Fin (r + 1), (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) ≤ K := fun α => by
    rw [hK]; gcongr; exact_mod_cast Nat.sub_le _ _
  set c : Φ × Fin (r + 1) → ℝ≥0 := fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) / K with hc
  have hc1 : ∀ α, c α ≤ 1 := fun α => div_le_one_of_le₀ (h_extend_scalars α) bot_le
  have h_alg_map_in_e : ∀ α, K * c α = (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) := fun α => by
    rcases eq_or_ne K 0 with h0 | h0
    · have h := h_extend_scalars α
      rw [h0] at h ⊢
      rw [zero_mul]; exact (le_antisymm h bot_le).symm
    · exact mul_div_cancel₀ _ h0
  have hM := matrix_word_data.smul_preserves_property_predicate_height_bounds K (large_sieve_inequality_sieve_inequality_bounds hT hσ pair_second_component J c hc1 hS)
  have hY : ∀ Z, (sieve_equidistribution.scaled_zmod_module ρ₀ J).Y Z =
      ((approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul (c α) (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).smul K).Y Z := by
    intro Z
    show (span_of_finset_pairwise Finset.univ fun α => _) = K • span_of_finset_pairwise Finset.univ fun α => c α • _
    rw [entropy_decomposition_determinant.probabilistic_independence_bounds.scalar_mul_sum_commutes]
    congr 1; funext α
    rw [smul_smul, h_alg_map_in_e]
    rfl
  have hKr : (K : ℝ) = r + ρ₀ := by rw [hK]; push_cast; ring
  intro X X' hX hX' τ h0 h1 hpr
  rw [hY, hY]
  have key := hM X X' hX hX' τ h0 h1 hpr
  rw [hKr] at key
  linarith

end spectral_character_approximation.normalization_structure.sieve_inequality_bounds
