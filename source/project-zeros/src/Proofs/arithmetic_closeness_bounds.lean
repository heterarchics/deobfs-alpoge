module

public import Proofs.sieve_equidistribution_estimate
import Proofs.rational_approximation_projection
import Proofs.weighted_prime_exception_bound
import Proofs.cone_divergence_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem arithmetic_inequality_for_large_G {G Λ epsilon_param_2 h_delta_5 : ℝ} (hG : 100 ≤ G) (hΛ : G ^ 100 ≤ Λ) (hε : epsilon_param_2 + h_delta_5 ≤ 1 / 2) :
    epsilon_param_2 + h_delta_5 + 1 / 8 + (G ^ 30 + G ^ 30 + 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G))) /
        (1 / (16 * G ^ 6) * Λ) < 1 := by
  have h_min_spec : 0 < G := by linarith
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < 1 / (16 * G ^ 6) * Λ := by positivity
  have e1 : 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G)) = 16000 * G ^ 9 := by field_simp; ring
  have valuation_ratio_id : (16000 : ℝ) ≤ G ^ 21 := by
    have : (100 : ℝ) ^ 21 ≤ G ^ 21 := pow_le_pow_left₀ (by norm_num) hG 21
    norm_num at this ⊢; linarith
  have g_pow_64_bound : (192 : ℝ) ≤ G ^ 64 := by
    have : (100 : ℝ) ^ 64 ≤ G ^ 64 := pow_le_pow_left₀ (by norm_num) hG 64
    norm_num at this ⊢; linarith
  have hnum : G ^ 30 + G ^ 30 + 16000 * G ^ 9 ≤ 3 * G ^ 30 := by
    have : 16000 * G ^ 9 ≤ G ^ 21 * G ^ 9 := mul_le_mul_of_nonneg_right valuation_ratio_id (by positivity)
    have e : G ^ 21 * G ^ 9 = G ^ 30 := by ring
    linarith
  have fraction_surj : (G ^ 30 + G ^ 30 + 2000 * (2 * G ^ 4) * (2 * (2 * G ^ 4) / (1 / G))) /
      (1 / (16 * G ^ 6) * Λ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hden, e1]
    have h1 : 1 / 4 * (1 / (16 * G ^ 6) * Λ) = Λ / (64 * G ^ 6) := by field_simp; ring
    rw [h1, le_div_iff₀ (by positivity)]
    have h2 : 3 * G ^ 30 * (64 * G ^ 6) = 192 * G ^ 36 := by ring
    have h3 : 192 * G ^ 36 ≤ G ^ 64 * G ^ 36 := mul_le_mul_of_nonneg_right g_pow_64_bound (by positivity)
    have h4 : G ^ 64 * G ^ 36 = G ^ 100 := by ring
    nlinarith [mul_le_mul_of_nonneg_right hnum (show (0 : ℝ) ≤ 64 * G ^ 6 by positivity)]
  linarith

private theorem bound_N_times_T_inv {T G : ℝ} (hT : 1000 ≤ T) (h_ideal_gen_prop : T ≤ G) : 9 / G ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have valuation_subring_integral : 0 < T := by linarith
  set t := T ^ (1 / 3 : ℝ) with ht
  have height_of_finite_family_nonneg : 0 < t := Real.rpow_pos_of_pos valuation_subring_integral _
  have implies_chain_step : T = t ^ 3 := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have hneg : T ^ (-((1 / 3 : ℝ) ^ 1)) = t⁻¹ := by
    rw [pow_one, Real.rpow_neg valuation_subring_integral.le]
  have eval_sum_result : (10 : ℝ) ≤ t := by
    have h := Real.rpow_le_rpow (by norm_num) hT (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have e : (1000 : ℝ) ^ (1 / 3 : ℝ) = 10 := by
      rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [e] at h
    exact h
  rw [hneg]
  have h_min_spec : 0 < G := by linarith
  calc 9 / G ≤ 9 / T := div_le_div_of_nonneg_left (by norm_num) valuation_subring_integral h_ideal_gen_prop
    _ = 9 / t ^ 3 := by rw [implies_chain_step]
    _ ≤ t⁻¹ := by
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ height_of_finite_family_nonneg]
      have h_sub_ne_zero : (9 : ℝ) ≤ t ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h_sub_ne_zero height_of_finite_family_nonneg.le]

theorem closeness_of_approximations {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {τ' : ℝ} (hτ : 0 < τ')
    (h_tendsto_5 : τ' ≤ sc.τ) (h_derivation_in : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {term_ojgglx growth_bound_member : ℝ} (h_xi_in_r : matrix_word_data.shift_invariance_bounds ξ (sc.G ^ 4) (sc.G ^ 30) term_ojgglx)
    (hyR : matrix_word_data.shift_invariance_bounds y (sc.G ^ 4) (sc.G ^ 30) growth_bound_member)
    {core_prime_bound yp : ∀ P : Nat.Primes, (product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F} {epsilon_param_2 h_delta_5 δ₀ : ℝ}
    (hε : epsilon_param_2 + h_delta_5 ≤ 1 / 2) (hξ : normalization_structure.approximation_condition_sieve_approximation sc τ' ξ core_prime_bound epsilon_param_2) (hy : normalization_structure.approximation_condition_sieve_approximation sc τ' y yp h_delta_5)
    (hD : sc.ω.weight_exception_sum_bound (1 / 8) fun P =>
      ∀ E : product_finite_type → σ → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable E → dist (core_prime_bound P E) (yp P E) ≤ δ₀) :
    corner_distance_structure ξ y (δ₀ + epsilon_param_2 + h_delta_5 + 2 * term_ojgglx + 2 * growth_bound_member + zmod_equidistribution_main.sieve_decay_power sc 1) := by
  intro X hX
  have hG : 100 ≤ sc.G := sc.sc_T_lower_bound.trans sc.t_upper_bound
  have h_min_spec : 0 < sc.G := by linarith
  have valuation_subring_integral : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
  have hτ1 : τ' ≤ 1 := by
    refine h_tendsto_5.trans (le_trans sc.tau_le_bound_2 (pow_le_one₀ (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le) ?_))
    rw [div_le_one valuation_subring_integral]
    exact sc.linear_log_cubic_bound.trans (by rw [div_le_iff₀ valuation_subring_integral]; nlinarith [sc.sc_T_lower_bound])
  have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω (hξ X hX) (hy X hX)) hD
  have h_main_bound_3 : sc.ω.weight_exception_sum_bound (epsilon_param_2 + h_delta_5 + 1 / 8) fun P =>
      dist (w.A.field_map P (ξ.Y X)) (w.A.field_map P (y.Y X)) ≤ δ₀ + epsilon_param_2 + h_delta_5 := by
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω cubic_diophantine_bound_for_helper_fn le_rfl fun P hP h => ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h_diag : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.scaled_component_has P hP).2 _
    have h_abs_m_eq : ∀ α, 10 * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ τ' * q α := fun α => by
      push_cast; linarith [hq α]
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h0 : τ' * q α ≤ q α := mul_le_of_le_one_left (Nat.cast_nonneg _) hτ1
      have : ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) ≤ q α := by
        have := h_abs_m_eq α
        have hc : (0 : ℝ) ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      exact_mod_cast this
    obtain ⟨E, trunc_error_bound, h_coord_pair⟩ := independent_mod_reduction (X := fun α o => X o α) hX hm
    have hpr : ∀ α, probability_x (fun o => (fun o α => E α o) o α ≠
        slice_by_fixed_q _ (fun o' => ((X o' α).val : ℤ)) o) ≤ τ' := fun α => by
      refine (h_coord_pair α).trans ?_
      have zero_character_bounded_denominator : (0 : ℝ) < q α := by
        have := (NeZero.ne (q α)); positivity
      rw [div_le_iff₀ zero_character_bounded_denominator]
      have := h_abs_m_eq α
      have hc : (0 : ℝ) ≤ (((P : ℕ) ^ sc.n : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have d1 := h1 (fun o α => E α o) trunc_error_bound hpr
    have d2 := h2 (fun o α => E α o) trunc_error_bound hpr
    have d3 := h3 (fun o α => E α o) trunc_error_bound
    have d3_trans : dist ((w.core P).core_morphism_map (core_prime_bound P fun o α => E α o)) ((w.core P).core_morphism_map (yp P fun o α => E α o)) ≤ δ₀ := by
      rw [(w.core P).core_map_is_isometry.dist_eq]; exact d3
    have t := dist_triangle4 (w.A.field_map P (ξ.Y X)) ((w.core P).core_morphism_map (core_prime_bound P fun o α => E α o))
      ((w.core P).core_morphism_map (yp P fun o α => E α o)) (w.A.field_map P (y.Y X))
    rw [dist_comm ((w.core P).core_morphism_map (yp P fun o α => E α o))] at t
    linarith
  have hS : sc.G ^ 4 + 2 * (1 / sc.G) ≤ 2 * sc.G ^ 4 := by
    have h1 : 1 / sc.G ≤ 1 := by rw [div_le_one h_min_spec]; linarith
    have h2 : (2 : ℝ) ≤ sc.G ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hG 4]
    linarith
  have key := w.dist_bound_via_covering (δ := 1 / sc.G) (S := 2 * sc.G ^ 4) (K := 1 / (16 * sc.G ^ 6))
    (h_xi_in_r X hX) (hyR X hX) (by positivity) hS hS (by positivity) sc.ω h_main_bound_3 (arithmetic_inequality_for_large_G hG hΛ hε)
  have hsq : Real.sqrt (8 * (2 * sc.G ^ 4) * (1 / (16 * sc.G ^ 6))) = 1 / sc.G := by
    rw [show 8 * (2 * sc.G ^ 4) * (1 / (16 * sc.G ^ 6)) = (1 / sc.G) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have implies_chain_step : (1000 : ℝ) ≤ sc.T := le_trans ((by norm_num : (1000 : ℝ) ≤ 10 ^ 3).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have h_sum_bound_3 := bound_N_times_T_inv implies_chain_step sc.t_upper_bound
  have e : zmod_equidistribution_main.sieve_decay_power sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  rw [hsq] at key
  rw [e]
  have bilinear_vanishing_main_implication : 9 / sc.G = 9 * (1 / sc.G) := by ring
  linarith

end spectral_character_approximation.sieve_equidistribution.approximation_bounds
