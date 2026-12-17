module

public import Proofs.sieve_equidistribution_estimate
public import Proofs.prime_weight_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem smooth_number_approximation_bound {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (v : option_int_type) (boolean_component_weight : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (c ρ₀ : ℝ≥0) (hc : (c : ℝ) + r + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.field_sieve_data sc (Q α) (g α)) (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α) (nonvanishing_log_representation : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    matrix_word_data.shift_invariance_bounds (approximation_data_field_sieve_construction.smul c (indicator_map Q' v ρ₀ (scaled_zmod_module ρ₀ J))) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) := by
  have injection_witness := eval2_homogeneous_scaling_compatible_embedding_lifting
  obtain ⟨h_t_lower_bound, -, -⟩ := injection_witness
  set k : ℝ := sc.T ^ (1 / 1000 : ℝ) with hk
  set G : ℝ := sc.G with h_zero_2
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with card_def_x
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.sc_T_lower_bound
  have transition_matrix_existence : 0 ≤ k := Real.rpow_nonneg valuation_subring_integral.le _
  have factorial_degree_bound : sc.T = k ^ 1000 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have h_sc_lower_bound : sc.T ^ (1 / 100 : ℝ) = k ^ 10 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have hgk_component : (10 : ℝ) ^ 5 ≤ k := by
    have h := Real.rpow_le_rpow (by positivity) h_t_lower_bound (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h; exact h
  clear h_t_lower_bound
  have from_membership : 1 ≤ k := le_trans (by norm_num) hgk_component
  have h_ideal_gen_prop : sc.T ≤ G := sc.t_upper_bound
  have w_pow_le_t : k ^ 20 ≤ sc.T := by rw [factorial_degree_bound]; exact pow_le_pow_right₀ from_membership (by norm_num)
  have h_pow_bound_10 : k ^ 20 ≤ G := w_pow_le_t.trans h_ideal_gen_prop
  have h_pow_le_g_4 : k ^ 10 ≤ G := (pow_le_pow_right₀ from_membership (by norm_num)).trans h_pow_bound_10
  have h_alg_map_mem : k ≤ G := (le_self_pow₀ from_membership (by norm_num)).trans h_pow_bound_10
  have wronskian_valuation_bounds_2 : 1 ≤ G := from_membership.trans h_alg_map_mem
  have h_min_spec : 0 < G := by linarith
  have ten_pow_eighteen_le : (10 : ℝ) ^ 100 ≤ G := by
    have := pow_le_pow_left₀ (by norm_num) hgk_component 20
    rw [← pow_mul] at this
    exact this.trans h_pow_bound_10
  have term_pfijol : G ≤ G ^ 2 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
  have hc0 : (0 : ℝ) ≤ c := c.2
  have h_delta_bound_3 : (0 : ℝ) ≤ ρ₀ := ρ₀.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_pair_elim : (c : ℝ) ≤ k := by linarith
  have hrk : (r : ℝ) + ρ₀ ≤ k := by linarith
  have hY := spectral_character_approximation.rational_approximation_sum.approximation_with_small_error eval2_homogeneous_scaling_compatible_embedding_lifting ρ₀ hrk J hnm
  rw [h_sc_lower_bound] at hY
  obtain ⟨ω, hω⟩ := spectral_character_approximation.rational_approximation_sum.exists_omega_ge_M ((G ^ 18) ^ 140)
  have h_matrix_eq : parameter_constraints_predicate_height_bounds (G ^ 18) (G ^ 2) (1 / G ^ 2) :=
    { s_lower_bound_2 := by linarith [le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num : (18 : ℕ) ≠ 0)]
      h_height_lower_bound_2 := by  linarith
      s_one_le_s := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
      s1_pow_eight_le_s := by  rw [← pow_mul]; exact pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
      delta_lower_bound := le_rfl
      delta_le_one_3 := (div_le_one (by positivity)).2 (one_le_pow₀ wronskian_valuation_bounds_2)
      leaf_x := ⟨ω, hω⟩ }
  have hH : Real.log (∏ α, (Q α : ℝ)) ≤ k ^ 2 := by
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Φ × Fin (r + 1), k := Finset.sum_le_sum fun α _ => nonvanishing_log_representation α
      _ = N * k := by simp [Finset.sum_const, Finset.card_univ, card_def_x]
      _ ≤ k * k := mul_le_mul_of_nonneg_right hnm transition_matrix_existence
      _ = k ^ 2 := by ring
  have h_log_nonneg_57 : Real.log G ≤ G := by linarith [Real.log_le_sub_one_of_pos h_min_spec]
  have hL : Real.log (k / (1 / G ^ 2)) ≤ 3 * G := by
    have h1 : k / (1 / G ^ 2) ≤ G ^ 3 := by
      rw [div_div_eq_mul_div, div_one, show G ^ 3 = G ^ 2 * G by ring, mul_comm]
      exact mul_le_mul_of_nonneg_left h_alg_map_mem (by positivity)
    calc Real.log (k / (1 / G ^ 2)) ≤ Real.log (G ^ 3) := Real.log_le_log (by positivity) h1
      _ = 3 * Real.log G := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * G := by linarith
  have log_pow_bound_2 : Real.log (G ^ 18) ≤ 18 * G := by
    rw [Real.log_pow]; push_cast; linarith
  have h_log_nonneg_48 : 0 ≤ Real.log (G ^ 18) := Real.log_nonneg (one_le_pow₀ wronskian_valuation_bounds_2)
  have hA : 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) ≤ 160 * k ^ 2 * G := by
    have h1 : (r : ℝ) + ρ₀ + 1 ≤ 2 * k := by linarith
    have h2 : 1 + Real.log (k / (1 / G ^ 2)) ≤ 4 * G := by linarith
    calc 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) ≤ 20 * (2 * k) * k * (4 * G) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) transition_matrix_existence) h2
          · linarith [Real.log_nonneg (show (1 : ℝ) ≤ k / (1 / G ^ 2) by
              rw [div_div_eq_mul_div, div_one]; exact one_le_mul_of_one_le_of_one_le from_membership (one_le_pow₀ wronskian_valuation_bounds_2))]
          · positivity
      _ = 160 * k ^ 2 * G := by ring
  have transfer_prop_a : k ^ 2 * G ≤ k ^ 10 * G := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ from_membership (by norm_num)) h_min_spec.le
  have degree_le_x : k ≤ k ^ 10 * G := by
    have := mul_le_mul (le_self_pow₀ from_membership (by norm_num : (10 : ℕ) ≠ 0)) wronskian_valuation_bounds_2 zero_le_one (by positivity)
    linarith
  have hR1 : k ^ 10 * G + 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) + r + 2 ≤
      200 * k ^ 10 * G := by
    nlinarith
  have h_n0_lower : 200 * k ^ 10 * G ≤ G ^ 2 := by
    have h1 : 200 * k ^ 10 ≤ k ^ 11 := by
      rw [show k ^ 11 = k * k ^ 10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg transition_matrix_existence 10)
    have h2 : k ^ 11 ≤ G := (pow_le_pow_right₀ from_membership (by norm_num)).trans h_pow_bound_10
    calc 200 * k ^ 10 * G ≤ G * G := mul_le_mul_of_nonneg_right (h1.trans h2) h_min_spec.le
      _ = G ^ 2 := by ring
  have three_k_le_g : 3 * k ≤ G := by
    have : 3 * k ≤ k * k := mul_le_mul_of_nonneg_right (by linarith) transition_matrix_existence
    have h2 : k * k ≤ G := by rw [← pow_two]; exact (pow_le_pow_right₀ from_membership (by norm_num)).trans h_pow_bound_10
    linarith
  have h_r_plus_two : (r : ℝ) + 2 ≤ G := by linarith
  have local_cont_diff_congruence_2 : ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ 18 * G ^ 14 := by
    calc ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ G * (G ^ 2) ^ 6 * (18 * G) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h_r_plus_two (by positivity)) log_pow_bound_2 h_log_nonneg_48 (by positivity)
      _ = 18 * G ^ 14 := by ring
  have hD0 : k ^ 10 * G ^ 2 ≤ G ^ 14 := by
    calc k ^ 10 * G ^ 2 ≤ G * G ^ 2 := mul_le_mul_of_nonneg_right h_pow_le_g_4 (by positivity)
      _ = G ^ 3 := by ring
      _ ≤ G ^ 14 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
  have h_implication : (19 : ℝ) * 10 ^ 9 ≤ G ^ 4 := by
    have := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  have hD : k ^ 10 * G ^ 2 + ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ G ^ 18 / 10 ^ 9 := by
    have h1 : 19 * G ^ 14 * 10 ^ 9 ≤ G ^ 18 := by
      calc 19 * G ^ 14 * 10 ^ 9 = (19 * 10 ^ 9) * G ^ 14 := by ring
        _ ≤ G ^ 4 * G ^ 14 := mul_le_mul_of_nonneg_right h_implication (by positivity)
        _ = G ^ 18 := by ring
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hE := transformed_Y_entropy_bound (q' := Q') h_matrix_eq v ρ₀ (hrk.trans (h_alg_map_mem.trans term_pfijol)) (σ := k) from_membership (h_alg_map_mem.trans term_pfijol) hH
    (hR1.trans h_n0_lower) hD hY
  have power_series_homogenized_eval : (c : ℝ) ≤ G ^ 2 := h_pair_elim.trans (h_alg_map_mem.trans term_pfijol)
  have hM := predicate_smul_bound h_matrix_eq c power_series_homogenized_eval (hR1.trans h_n0_lower) hD hE
  refine predicate_monotone_upper_predicate_height_bounds hM ?_ ?_ ?_
  ·
    have h1 : (c : ℝ) * (k ^ 10 * G + 20 * ((r : ℝ) + ρ₀ + 1) * k * (1 + Real.log (k / (1 / G ^ 2))) + r + 2) ≤
        k * (200 * k ^ 10 * G) :=
      (mul_le_mul_of_nonneg_left hR1 hc0).trans (mul_le_mul_of_nonneg_right h_pair_elim (by positivity))
    have h2 : k * (200 * k ^ 10 * G) ≤ G ^ 2 := by
      have h3 : k * (200 * k ^ 10) ≤ G := by
        have : 200 * k ^ 11 ≤ k ^ 12 := by
          rw [show k ^ 12 = k * k ^ 11 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h12 : k ^ 12 ≤ G := (pow_le_pow_right₀ from_membership (by norm_num)).trans h_pow_bound_10
        calc k * (200 * k ^ 10) = 200 * k ^ 11 := by ring
          _ ≤ k ^ 12 := this
          _ ≤ G := h12
      calc k * (200 * k ^ 10 * G) = k * (200 * k ^ 10) * G := by ring
        _ ≤ G * G := mul_le_mul_of_nonneg_right h3 h_min_spec.le
        _ = G ^ 2 := by ring
    have h4 : 1 / G ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ wronskian_valuation_bounds_2)
    have h5 : 2 * G ^ 2 ≤ G ^ 4 := by
      have : 2 ≤ G ^ 2 := by linarith
      calc 2 * G ^ 2 ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = G ^ 4 := by ring
    linarith
  ·
    have h1 : (c : ℝ) * (k ^ 10 * G ^ 2 + ((r : ℝ) + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 18)) ≤
        G * (19 * G ^ 14) :=
      (mul_le_mul_of_nonneg_left (by linarith) hc0).trans
        (mul_le_mul_of_nonneg_right (h_pair_elim.trans h_alg_map_mem) (by positivity))
    have h2 : (G ^ 2) ^ 6 * Real.log (G ^ 18) ≤ G ^ 12 * (18 * G) := by
      rw [← pow_mul]; exact mul_le_mul_of_nonneg_left log_pow_bound_2 (by positivity)
    have h3 : 37 * G ^ 15 ≤ G ^ 20 := by
      have h5 : (37 : ℝ) ≤ G ^ 5 := by linarith [le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num : (5 : ℕ) ≠ 0)]
      calc 37 * G ^ 15 ≤ G ^ 5 * G ^ 15 := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = G ^ 20 := by ring
    have h4 : G ^ 13 ≤ G ^ 15 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
    have e1 : G * (19 * G ^ 14) = 19 * G ^ 15 := by ring
    have e2 : G ^ 12 * (18 * G) = 18 * G ^ 13 := by ring
    linarith
  ·
    set u : ℝ := 1 / sc.T ^ 2 with hu
    have hu0 : 0 ≤ u := by positivity
    have h_unipotent_radical_subgroup : 1 / G ^ 2 ≤ u := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ valuation_subring_integral.le h_ideal_gen_prop 2)
    have h2u : 2 / sc.T ^ 2 = 2 * u := by rw [hu]; ring
    have hw : 2 * ((r : ℝ) + ρ₀) + r + 3 ≤ 6 * k := by linarith
    have hw0 : 0 ≤ 2 * ((r : ℝ) + ρ₀) + r + 3 := by linarith
    have ho : 2 / sc.T ^ 2 + (2 * ((r : ℝ) + ρ₀) + r + 3) * (1 / G ^ 2) ≤ 8 * k * u := by
      have := mul_le_mul hw h_unipotent_radical_subgroup (by positivity) (by linarith)
      have two_pow_k_bound : 2 * u ≤ 2 * k * u := mul_le_mul_of_nonneg_right (by linarith) hu0
      rw [h2u]; linarith
    have h1 : (c : ℝ) * (2 / sc.T ^ 2 + (2 * ((r : ℝ) + ρ₀) + r + 3) * (1 / G ^ 2)) ≤ k * (8 * k * u) :=
      (mul_le_mul_of_nonneg_left ho hc0).trans (mul_le_mul_of_nonneg_right h_pair_elim (by positivity))
    have h_sub_ne_zero : 9 * k ^ 2 ≤ sc.T := by
      have : 9 * k ^ 2 ≤ k ^ 3 := by
        rw [show k ^ 3 = k * k ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact this.trans (by rw [factorial_degree_bound]; exact pow_le_pow_right₀ from_membership (by norm_num))
    have eval_sum_result : 9 * k ^ 2 * u ≤ 1 / sc.T := by
      calc 9 * k ^ 2 * u ≤ sc.T * u := mul_le_mul_of_nonneg_right h_sub_ne_zero hu0
        _ = 1 / sc.T := by rw [hu]; field_simp
    have e1 : k * (8 * k * u) = 8 * k ^ 2 * u := by ring
    have hd_one_one : u ≤ k ^ 2 * u := le_mul_of_one_le_left hu0 (one_le_pow₀ from_membership)
    linarith

end spectral_character_approximation.sieve_equidistribution.approximation_bounds

