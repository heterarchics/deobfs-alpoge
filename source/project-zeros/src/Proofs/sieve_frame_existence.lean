module
public import Proofs.spectral_frame_parameters
public import Proofs.prime_sum_lower_bounds
public import Proofs.partial_prime_product

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem main_frame_existence (hH : uniform_nonempty_property) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : main_construction_data_additive_combinatorics_sieve), isometry_on_units w.A →
    ∀ (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ), approx_condition_D c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (ch : Finset σ) (q' : σ → ℕ), (∀ α, 1 ≤ q' α) →
      (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∃ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z ∧ Function.Injective Q ∧
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) ∧ ∑ j, Real.log (Q j) ≤ 2 * z ∧
      (∀ j, A j = ch.filter fun α => ((∏ i ∈ Finset.univ.filter (· < j), (Q i : ℕ) : ℕ) : ℝ) * sc.T * q' α *
        (g.β * sc.T) ^ (2 * c') ≤ q α) ∧
      (∀ j, ∀ X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1), uniform_random_variable (fun ω k => X k ω) →
        N * ∑ α ∈ A j, sum_of_integrals sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.apply_pl_b_to_v (Q j) (w.build_mf_from_j_x N J X) (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω (Q j) (A j) X)) ∧
      ∀ α ∈ ch, (product_primes_containing Q A α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α ∧
        Real.log (q α) - Real.log (q' α) - (2 * c' + 1) * Real.log (g.β * sc.T) ≤ Real.log (product_primes_containing Q A α) := by
  obtain ⟨c0, hc0⟩ := main_existence_theorem_spectral_character_approximation hH
  refine ⟨max c0 4, ?_⟩
  intro c' hc' w hw sc g S z hm σ _ _ N a q Ω _ hfr J ch q' h_radius hch
  have h_c0_ne_zero : c0 ≤ c' := le_trans (le_max_left _ _) hc'
  have h_c_sq_bound : 4 ≤ c' := le_trans (le_max_right _ _) hc'
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_z_lower := hm.h_z_lower_bound
  have h_height_bound_6 : (100 : ℝ) ≤ S := h_z_lower.trans hm.kappa_z_bound
  have alg_dep_matroid_closure : S ^ 4 ≤ sc.T := (pow_le_pow_right₀ (by linarith) h_c_sq_bound).trans hm.s_bound_t
  have z_sub_x_ne_zero : (100 : ℝ) ^ 4 ≤ sc.T := (pow_le_pow_left₀ (by norm_num) h_height_bound_6 4).trans alg_dep_matroid_closure
  have valuation_power_ratio_2 : (4 * 10 ^ 6 : ℝ) ≤ sc.T := by norm_num at z_sub_x_ne_zero ⊢; linarith
  have hr := hm.beta_T_bounds
  simp only [main_hypothesis_bundle_main_sieve_estimate, integral_section_main] at hr
  have beta_in_t : sc.T ^ c' ≤ g.β := hr.2.2.2.1
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans beta_in_t
  have cumulative_implication : 1 ≤ Real.log (sc.T / 4) := by
    have he := Real.exp_one_lt_d9
    have := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ sc.T / 4)
    rwa [Real.log_exp] at this
  have sum_log_norm_bound : S * Real.log sc.T ≤ sc.T / 8 := by
    have hS2 : (256 : ℝ) ≤ S ^ 2 := by nlinarith
    have sixteen_le_s : (16 * S) ^ 2 ≤ sc.T := by
      calc (16 * S) ^ 2 = 256 * S ^ 2 := by ring
        _ ≤ S ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_right hS2 (sq_nonneg S)
        _ = S ^ 4 := by ring
        _ ≤ sc.T := alg_dep_matroid_closure
    have hsq : 16 * S ≤ Real.sqrt sc.T := (le_abs_self _).trans (Real.abs_le_sqrt sixteen_le_s)
    have h_sqrt_pos_3 : 0 < Real.sqrt sc.T := Real.sqrt_pos.2 valuation_subring_integral
    have h_log_abs_norm : Real.log sc.T ≤ 2 * Real.sqrt sc.T := by
      have h1 := Real.log_le_sub_one_of_pos h_sqrt_pos_3
      rw [Real.log_sqrt valuation_subring_integral.le] at h1
      linarith
    have hss := Real.mul_self_sqrt valuation_subring_integral.le
    calc S * Real.log sc.T ≤ S * (2 * Real.sqrt sc.T) :=
          mul_le_mul_of_nonneg_left h_log_abs_norm (by linarith)
      _ ≤ (Real.sqrt sc.T / 16) * (2 * Real.sqrt sc.T) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = Real.sqrt sc.T * Real.sqrt sc.T / 8 := by ring
      _ = sc.T / 8 := by rw [hss]
  generalize h_u_exists_2 : (g.β * sc.T) ^ (2 * c') = u at hch ⊢
  have hu : 1 ≤ u := by
    rw [← h_u_exists_2]
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le one_le_exp_beta (by linarith))
  have hG : ∀ (A : Finset σ) (Ps : Finset Nat.Primes), Ps ⊆ primes_in_interval_additive_combinatorics_sieve (sc.T / 4) sc.T →
      sc.T / 8 ≤ ∑ P ∈ Ps, Real.log P → ∃ P ∈ Ps, ∀ X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1),
        uniform_random_variable (fun ω k => X k ω) →
        N * ∑ α ∈ A, sum_of_integrals sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.apply_pl_b_to_v P (w.build_mf_from_j_x N J X) (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω P A X) :=
    fun A Ps hPs top_val_eq => hc0 c' h_c0_ne_zero w hw sc g S z hm σ N a q Ω hfr J A Ps hPs top_val_eq
  obtain ⟨m, Q, cone_satisfaction, multi_index_state_construction⟩ := partial_prime_product.choice_exists_for_large_eprime ch sc.T u z S q q' _ valuation_subring_integral cumulative_implication hu h_radius
    hfr.log_q_le_t hm.kappa_z_bound sum_log_norm_bound (fun E hE => log_primes_sum_lower_bound_large_T valuation_power_ratio_2 E hE) hG
  have prime_le_pb : ∀ j, sc.T / 4 ≤ ((Q j : ℕ) : ℝ) ∧ ((Q j : ℕ) : ℝ) ≤ sc.T :=
    fun j => partial_prime_product.prime_in_interval_bounds valuation_subring_integral.le (cone_satisfaction.mem j)
  have h_log_eq : ∀ j, 1 ≤ Real.log ((Q j : ℕ) : ℝ) :=
    fun j => cumulative_implication.trans (Real.log_le_log (by linarith) (prime_le_pb j).1)
  have neg_vec_bound := partial_prime_product.product_log_bound_partial_prime_product valuation_subring_integral.le hu h_radius hfr.log_q_le_t (by linarith)
    (fun j => (prime_le_pb j).2) cone_satisfaction.ne
  have hpp : ∀ j : Fin m, (∏ i ∈ Finset.univ.filter (· < j), (Q i : ℕ)) = partial_prime_product.pp Q j :=
    partial_prime_product.pp_eq_filter_product Q
  refine ⟨m, Q, fun j => partial_prime_product.filter_by_product_bound ch sc.T u q q' Q j, ?_, cone_satisfaction.inj, prime_le_pb, ?_,
    fun j => ?_, cone_satisfaction.defect_term, ?_⟩
  · have := partial_prime_product.pp_log_lower_bound Q h_log_eq m le_rfl
    linarith
  · have hsum : ∑ j, Real.log ((Q j : ℕ) : ℝ) = Real.log (partial_prime_product.pp Q m) := by
      rw [partial_prime_product.pp_full_product Q, Nat.cast_prod, Real.log_prod]
      intro i _
      exact_mod_cast (Q i).2.pos.ne'
    rw [hsum]
    linarith
  · ext α
    simp only [partial_prime_product.filter_by_product_bound, Finset.mem_filter, hpp]
  · intro α hα
    have zero_character_bounded_denominator : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have q_ne_zero_6 : (0 : ℝ) < q' α := by exact_mod_cast h_radius α
    have hu0 : 0 < u := by linarith
    have h_measurable_5 : ∃ j, ¬ ((partial_prime_product.pp Q j : ℝ) * sc.T * q' α * u ≤ q α) := ⟨m, multi_index_state_construction α hα⟩
    have hk : ¬ ((partial_prime_product.pp Q (Nat.find h_measurable_5) : ℝ) * sc.T * q' α * u ≤ q α) :=
      Nat.find_spec h_measurable_5
    have final_assembly_result : Nat.find h_measurable_5 ≤ m := Nat.find_min' h_measurable_5 (multi_index_state_construction α hα)
    have hlt : ∀ j < Nat.find h_measurable_5, (partial_prime_product.pp Q j : ℝ) * sc.T * q' α * u ≤ q α :=
      fun j hj => not_not.1 (Nat.find_min h_measurable_5 hj)
    have hanti : ∀ i j, i ≤ j → (partial_prime_product.pp Q j : ℝ) * sc.T * q' α * u ≤ q α →
        (partial_prime_product.pp Q i : ℝ) * sc.T * q' α * u ≤ q α := fun i j hij h_scaled_product_cont =>
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast partial_prime_product.pp_monotone_partial_prime_product Q hij) valuation_subring_integral.le) q_ne_zero_6.le) hu0.le) h_scaled_product_cont
    generalize Nat.find h_measurable_5 = k at hk final_assembly_result hlt
    have H_product_rule : product_primes_containing Q (fun j => partial_prime_product.filter_by_product_bound ch sc.T u q q' Q j) α =
        partial_prime_product.pp Q k := by
      unfold product_primes_containing partial_prime_product.pp
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, partial_prime_product.filter_by_product_bound, hα]
      constructor
      · intro hj
        by_contra h
        push_neg at h
        exact hk (hanti k j h hj)
      · intro hj
        exact hlt j hj
    rw [H_product_rule]
    have hp0 : (0 : ℝ) < partial_prime_product.pp Q k := by exact_mod_cast partial_prime_product.pp_pos Q k
    constructor
    · rcases Nat.eq_zero_or_pos k with transition_matrix_existence | transition_matrix_existence
      · subst transition_matrix_existence
        simpa [partial_prime_product.pp] using hch α hα
      · have hF := hlt (k - 1) (by omega)
        have hs := partial_prime_product.pp_succ Q (j := k - 1) (by omega)
        rw [Nat.sub_add_cancel transition_matrix_existence] at hs
        rw [hs, Nat.cast_mul]
        have hp1 : (0 : ℝ) ≤ partial_prime_product.pp Q (k - 1) := by positivity
        exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (prime_le_pb _).2 hp1) q_ne_zero_6.le) hu0.le) hF
    · push_neg at hk
      have nonvanishing_log_representation := Real.log_lt_log zero_character_bounded_denominator hk
      rw [Real.log_mul (mul_pos (mul_pos hp0 valuation_subring_integral) q_ne_zero_6).ne' hu0.ne',
        Real.log_mul (mul_pos hp0 valuation_subring_integral).ne' q_ne_zero_6.ne', Real.log_mul hp0.ne' valuation_subring_integral.ne', ← h_u_exists_2,
        Real.log_pow] at nonvanishing_log_representation
      have h_bound_122 : Real.log sc.T ≤ Real.log (g.β * sc.T) :=
        Real.log_le_log valuation_subring_integral (le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta)
      push_cast at nonvanishing_log_representation
      linarith

end spectral_character_approximation
