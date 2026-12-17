module
public import Proofs.multidimensional_sieve_approximation
public import Proofs.energy_bound_induction
public import Proofs.main_inequality_points
public import Proofs.box_op_join_idempotent
public import Proofs.diophantine_inequality_main
public import Proofs.cocycle_fourier_bound
public import Proofs.approximation_bounded
public import Proofs.diophantine_approximation_bounds_2
public import Proofs.diophantine_chain_extension
public import Proofs.gauss_sum_bound
public import Proofs.sieve_constant_bounds
public import Proofs.additive_sieve_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair

private theorem condition_monotone_in_c_multidimensional_sieve {c c' : ℕ} (hcc : c ≤ c') {sc : sieve_parameter_context} {g : Parameters} (hT : (100 : ℝ) ≤ sc.T)
    (beta_in_t : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl h_pl_type σ : Type} [Fintype σ] {e : root_continuity_and_factorization Pl h_pl_type σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : sieve_data_structure_multidimensional_sieve c' sc g e st m l L q₀ N Q H) :
    sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have h_continuous_3 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ analytic_approx hcc
  have h_beta_bound_12 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ beta_in_t hcc
  refine { h with n_at_least_eight := fun α => ?_, q_lower_bound := fun α => ?_, q_lower_bound_4 := fun α => ?_, j_n_bound := fun π => ?_ }
  · have h1 := h.n_at_least_eight α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.q_lower_bound α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.q_lower_bound_4 α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.j_n_bound π
    have hH : 0 ≤ H := le_trans zero_le_one h.H_at_least_one
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

private theorem cardinality_and_parameter_bounds {c : ℕ} (hc : 1 ≤ c) {sc : sieve_parameter_context} {g : Parameters} (hR : main_hypothesis_bundle_main_sieve_estimate c sc g) {σ' : ℝ≥0}
    (hσ1 : 1 ≤ σ') {Θ : ℝ} (beta_in_t : Real.log (g.β * sc.T) ≤ Θ) (h_sep : sc.n * Real.log sc.Y ≤ Θ)
    (hΛ : ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ) :
    (100 : ℝ) ≤ sc.T ∧ 1 ≤ g.β * sc.T ∧ 0 ≤ sc.Y ∧ 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ ∧
      ∀ c' : ℕ, c' ≤ c → ((σ' : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_sc_lower_bound
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx hc
    linarith
  have h_product_ge_one : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨h_sc_lower_bound, by linarith, ?_, ?_, ?_, ?_⟩
  · have h1 : (g.β * sc.T) ^ c ≤ sc.lo := hR.2.2.2.2.1
    have h2 : sc.lo ≤ sc.Y := sc.lo_bounded_by_Y
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
    linarith
  · have h1 : (2 : ℝ) ≤ Real.log (g.β * sc.T) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 2 ≤ 10000 := by
        have h0 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ Real.log sc.Y := sc.log_Y_at_least_one
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith
  · intro c' hc'
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T := by
      have ha : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
      have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := le_trans analytic_approx sc.t_upper_bound
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha wronskian_valuation_bounds_2) analytic_approx
    exact le_trans (pow_le_pow_right₀ h1 hc') hΛ

private theorem power_bound_K_times_theta {K a c : ℕ} (hc : a + K ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) : (K : ℝ) * Θ ^ a ≤ Θ ^ c := by
  have hcs : c = a + (c - a) := by omega
  rw [hcs, pow_add, mul_comm (Θ ^ a)]
  have h1 : (K : ℝ) ≤ Θ ^ (c - a) := by
    have h2 : (K : ℝ) ≤ 2 ^ (c - a) := by
      have h3 : K < 2 ^ K := Nat.lt_two_pow_self
      have h4 : 2 ^ K ≤ 2 ^ (c - a) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (le_of_lt (lt_of_lt_of_le h3 h4))
    exact le_trans h2 (pow_le_pow_left₀ (by norm_num) hΘ _)
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)

private theorem key_algebraic_inequality_multidimensional_sieve {k σ S Dg approx_construction ny frame_param T r_param phi_param Φ dual_map_x M supported_by_K_only hi ϖ sc_apply h_kr_sq_log_nonneg : ℝ}
    (from_membership : 1 ≤ k) (hσ : 1 ≤ σ) (hT : 0 < T) (analytic_approx : 1 ≤ T) (hM : 1 ≤ M) (nonneg_bound_5 : 0 ≤ h_kr_sq_log_nonneg) (sqrt_card_le : h_kr_sq_log_nonneg ≤ M) (h_sqrt_two_le : σ ≤ sc_apply)
    (hhi : 0 ≤ hi) (hϖ : 0 ≤ ϖ) (supported_by_k_3 : 0 ≤ supported_by_K_only) (h_theta_lower : 0 ≤ r_param) (nonneg_bound_3 : 0 ≤ phi_param) (mf_height_exponent_bound : r_param ≤ Φ) (theta_in_adjoin : phi_param ≤ Φ)
    (prop_2 : 1 ≤ Φ) (forall_degree_cond : (14 * supported_by_K_only + 4) * Φ ≤ dual_map_x)
    (bound_monotone_exponent : approx_construction ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + phi_param * M * (hi ^ 2 + M * k ^ 2 * sc_apply + k ^ 2 * σ ^ 2 / T))
    (hcs : ny ≤ S + T⁻¹)
    (ideal_restriction_norm_bound : k * σ * S - Dg - (supported_by_K_only * r_param * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * h_kr_sq_log_nonneg) + k * σ * T⁻¹) ≤ frame_param) :
    approx_construction + (k * σ) ^ 2 * ny - 2 * (k * σ) * frame_param ≤
      dual_map_x * M * (k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * sc_apply + k ^ 2 * σ ^ 2 / T) := by
  have transition_matrix_existence : 0 ≤ k := by linarith
  have h_sigma_exists : 0 ≤ σ := by linarith
  have hA : 0 ≤ k * σ := mul_nonneg transition_matrix_existence h_sigma_exists
  have omega1_relation : 0 ≤ M := by linarith
  have phi_zero : 0 ≤ Φ := le_trans h_theta_lower mf_height_exponent_bound
  have hb₁ : 0 ≤ k * hi * σ * ϖ := by positivity
  have hb₂ : 0 ≤ hi ^ 2 := sq_nonneg _
  have h_nonneg_trans : 0 ≤ sc_apply := le_trans h_sigma_exists h_sqrt_two_le
  have hd3 : 0 ≤ M * k ^ 2 * sc_apply := by positivity
  have h_5 : 0 ≤ k ^ 2 * σ ^ 2 / T := by positivity
  have hT' : k ^ 2 * σ ^ 2 / T = (k * σ) ^ 2 * T⁻¹ := by rw [div_eq_mul_inv]; ring
  have h_transpose_eq : k * σ * (k * σ * T⁻¹) = k ^ 2 * σ ^ 2 / T := by rw [hT']; ring
  obtain ⟨E, hE⟩ : ∃ E, E = supported_by_K_only * r_param * (M * (hi * ϖ + k) + (k + 1) * 2 * h_kr_sq_log_nonneg) := ⟨_, rfl⟩
  obtain ⟨lie_adjugation_intertwining, lie_adj_intertwining⟩ : ∃ lie_adjugation_intertwining, lie_adjugation_intertwining = supported_by_K_only * r_param * ((k + 1) * (σ / T ^ 2) * h_kr_sq_log_nonneg) := ⟨_, rfl⟩
  have hsplit : supported_by_K_only * r_param * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * h_kr_sq_log_nonneg) = E + lie_adjugation_intertwining := by rw [hE, lie_adj_intertwining]; ring
  rw [hsplit] at ideal_restriction_norm_bound
  have e1 : (k * σ) ^ 2 * ny ≤ (k * σ) ^ 2 * S + k ^ 2 * σ ^ 2 / T := by
    have := mul_le_mul_of_nonneg_left hcs (sq_nonneg (k * σ))
    rw [hT']
    linarith [this, show (k * σ) ^ 2 * (S + T⁻¹) = (k * σ) ^ 2 * S + (k * σ) ^ 2 * T⁻¹ by ring]
  have e2 : 2 * (k * σ) * (k * σ * S - Dg - (E + lie_adjugation_intertwining + k * σ * T⁻¹)) ≤ 2 * (k * σ) * frame_param :=
    mul_le_mul_of_nonneg_left ideal_restriction_norm_bound (by positivity)
  have finrank_dual_sum : 2 * (k * σ) * (k * σ * S - Dg - (E + lie_adjugation_intertwining + k * σ * T⁻¹)) =
      2 * ((k * σ) ^ 2 * S) - 2 * (k * σ) * Dg - 2 * (k * σ) * E - 2 * (k * σ) * lie_adjugation_intertwining - 2 * (k ^ 2 * σ ^ 2 / T) := by
    rw [← h_transpose_eq]; ring
  have e0 : k ^ 2 * σ ^ 2 * S = (k * σ) ^ 2 * S := by ring
  have block_matrix_product_first_entry : 2 * k * σ * Dg = 2 * (k * σ) * Dg := by ring
  have h1 : approx_construction + (k * σ) ^ 2 * ny - 2 * (k * σ) * frame_param ≤
      phi_param * M * (hi ^ 2 + M * k ^ 2 * sc_apply + k ^ 2 * σ ^ 2 / T) + 3 * (k ^ 2 * σ ^ 2 / T) + 2 * (k * σ) * E +
        2 * (k * σ) * lie_adjugation_intertwining := by
    linarith
  have h2b : 2 * (k * σ) * lie_adjugation_intertwining ≤ 4 * supported_by_K_only * Φ * M * (k ^ 2 * σ ^ 2 / T) := by
    have t_inv_span_singleton : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ analytic_approx
    have eT : σ / T ^ 2 = σ / T * T⁻¹ := by rw [div_eq_mul_inv, div_eq_mul_inv, pow_two, mul_inv]; ring
    have hq : σ / T ^ 2 ≤ σ / T := by
      rw [eT]; exact mul_le_of_le_one_right (div_nonneg h_sigma_exists hT.le) t_inv_span_singleton
    have f1 : (k + 1) * (σ / T ^ 2) * h_kr_sq_log_nonneg ≤ (2 * k) * (σ / T) * M :=
      mul_le_mul (mul_le_mul (by linarith) hq (by positivity) (by positivity)) sqrt_card_le nonneg_bound_5 (by positivity)
    have f2 : k * σ * ((2 * k) * (σ / T) * M) = 2 * M * (k ^ 2 * σ ^ 2 / T) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    have swap_first_second_components : 2 * (k * σ) * lie_adjugation_intertwining ≤ 2 * supported_by_K_only * r_param * (2 * M * (k ^ 2 * σ ^ 2 / T)) := by
      calc 2 * (k * σ) * lie_adjugation_intertwining = 2 * supported_by_K_only * r_param * (k * σ * ((k + 1) * (σ / T ^ 2) * h_kr_sq_log_nonneg)) := by rw [lie_adj_intertwining]; ring
        _ ≤ 2 * supported_by_K_only * r_param * (k * σ * ((2 * k) * (σ / T) * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f1 hA) (by positivity)
        _ = 2 * supported_by_K_only * r_param * (2 * M * (k ^ 2 * σ ^ 2 / T)) := by rw [f2]
    have pair_four_eq_and := mul_le_mul_of_nonneg_left mf_height_exponent_bound (by positivity : (0 : ℝ) ≤ 4 * supported_by_K_only * M * (k ^ 2 * σ ^ 2 / T))
    calc 2 * (k * σ) * lie_adjugation_intertwining ≤ 2 * supported_by_K_only * r_param * (2 * M * (k ^ 2 * σ ^ 2 / T)) := swap_first_second_components
      _ = (4 * supported_by_K_only * M * (k ^ 2 * σ ^ 2 / T)) * r_param := by ring
      _ ≤ (4 * supported_by_K_only * M * (k ^ 2 * σ ^ 2 / T)) * Φ := pair_four_eq_and
      _ = 4 * supported_by_K_only * Φ * M * (k ^ 2 * σ ^ 2 / T) := by ring
  have h2 : 2 * (k * σ) * E ≤ 10 * supported_by_K_only * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * sc_apply) := by
    have u1 : (k + 1) * 2 * h_kr_sq_log_nonneg ≤ 4 * k * M := by
      have a1 : (k + 1) * 2 * h_kr_sq_log_nonneg ≤ (2 * k) * 2 * h_kr_sq_log_nonneg :=
        mul_le_mul_of_nonneg_right (by linarith) nonneg_bound_5
      have a2 : 4 * k * h_kr_sq_log_nonneg ≤ 4 * k * M := mul_le_mul_of_nonneg_left sqrt_card_le (by linarith)
      linarith
    have primrec_snd_unpair : k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * h_kr_sq_log_nonneg) ≤
        M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * sc_apply) := by
      have v1 : k * σ * ((k + 1) * 2 * h_kr_sq_log_nonneg) ≤ k * σ * (4 * k * M) := mul_le_mul_of_nonneg_left u1 hA
      have v2 : M * (k ^ 2 * σ) ≤ M * (M * k ^ 2 * sc_apply) := by
        have period_matrix_col0 : k ^ 2 * σ ≤ k ^ 2 * sc_apply := mul_le_mul_of_nonneg_left h_sqrt_two_le (sq_nonneg k)
        have geodesic_triangle_bound : k ^ 2 * sc_apply ≤ M * (k ^ 2 * sc_apply) := le_mul_of_one_le_left (by positivity) hM
        have := le_trans period_matrix_col0 geodesic_triangle_bound
        have := mul_le_mul_of_nonneg_left this omega1_relation
        linarith [show M * (M * (k ^ 2 * sc_apply)) = M * (M * k ^ 2 * sc_apply) by ring]
      have e : k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * h_kr_sq_log_nonneg) =
          M * (k * hi * σ * ϖ) + M * (k ^ 2 * σ) + k * σ * ((k + 1) * 2 * h_kr_sq_log_nonneg) := by ring
      have e' : k * σ * (4 * k * M) = 4 * (M * (k ^ 2 * σ)) := by ring
      linarith
    have witt_vector_generator_root_height_bounds_3_2 : 2 * (k * σ) * E = 2 * supported_by_K_only * r_param * (k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * h_kr_sq_log_nonneg)) := by
      rw [hE]; ring
    have u4 : 2 * supported_by_K_only * r_param * (k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * h_kr_sq_log_nonneg)) ≤
        2 * supported_by_K_only * r_param * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * sc_apply)) :=
      mul_le_mul_of_nonneg_left primrec_snd_unpair (by positivity)
    have h_snd_bound : 2 * supported_by_K_only * r_param * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * sc_apply)) ≤
        2 * supported_by_K_only * Φ * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * sc_apply)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left mf_height_exponent_bound (by positivity)
    have h_inv_pow6_lower : 2 * supported_by_K_only * Φ * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * sc_apply)) ≤
        10 * supported_by_K_only * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * sc_apply) := by
      have : 0 ≤ supported_by_K_only * Φ * M * (k * hi * σ * ϖ) := by positivity
      linarith
    linarith
  obtain ⟨B, hB⟩ : ∃ B, B = k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * sc_apply + k ^ 2 * σ ^ 2 / T := ⟨_, rfl⟩
  rw [← hB]
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have h3 : phi_param * M * (hi ^ 2 + M * k ^ 2 * sc_apply + k ^ 2 * σ ^ 2 / T) ≤ Φ * M * B := by
    have : hi ^ 2 + M * k ^ 2 * sc_apply + k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    have h' : phi_param * M ≤ Φ * M := mul_le_mul_of_nonneg_right theta_in_adjoin omega1_relation
    calc phi_param * M * (hi ^ 2 + M * k ^ 2 * sc_apply + k ^ 2 * σ ^ 2 / T) ≤ phi_param * M * B :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ Φ * M * B := mul_le_mul_of_nonneg_right h' hB0
  have h_submodule_span : 1 ≤ Φ * M := one_le_mul_of_one_le_of_one_le prop_2 hM
  have h4 : 3 * (k ^ 2 * σ ^ 2 / T) ≤ 3 * Φ * M * B := by
    have h' : k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    have h'' : B ≤ Φ * M * B := le_mul_of_one_le_left hB0 h_submodule_span
    linarith
  have h5 : 10 * supported_by_K_only * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * sc_apply) ≤ 10 * supported_by_K_only * Φ * M * B := by
    have h' : k * hi * σ * ϖ + M * k ^ 2 * sc_apply ≤ B := by rw [hB]; linarith
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_right forall_degree_cond (mul_nonneg omega1_relation hB0)
  have nonzero_weight_existence_main_implication_chains_2 : dual_map_x * M * B = dual_map_x * (M * B) := by ring
  rw [nonzero_weight_existence_main_implication_chains_2]
  have h_alg_dependence : 4 * supported_by_K_only * Φ * M * (k ^ 2 * σ ^ 2 / T) ≤ 4 * supported_by_K_only * Φ * M * B := by
    have h' : k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  linarith [h1, h2, h2b, h3, h4, h5, h_alg_dependence, reduction_coordinate_height_dichotomy]

set_option maxHeartbeats 800000 in
theorem exact (hS : uniform_nonempty_property) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (analytic_tangent_kernel_series : ℝ), 2 ≤ analytic_tangent_kernel_series → h_j_n_bound_condition e N 1 analytic_tangent_kernel_series → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
      sc.n * Real.log sc.Y ≤ Θ → Real.log H ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → (∀ u, ν u ≠ 0 ∧ ν u ≠ 1) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : product_finite_type → Box N), uniform_random_variable Z →
    ∀ D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k, (∀ u, D.g u = foldr_update (ν u)) → (∀ u, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ D.R u ∧ (D.R u : ℝ) ≤ sc.G ^ 7) →
      (∀ u, dist (D.z u) (σ' • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν u) N).Y Z) ≤ 2 + (σ' : ℝ) / sc.T ^ 2) →
      (∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, integrated ℓ D.mk_step_function_data v q ≤
        Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T)) ∧
      ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
        dist (D.mk_step_function_data.support_pair ((s : ℚ), 1))
            (((k : ℝ≥0) * σ') • (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) s N).Y Z) ^ 2 ≤
          Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log analytic_tangent_kernel_series / analytic_tangent_kernel_series) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨mod_Mprime_lift, hC⟩ := main_approximation_existence_multidimensional_sieve hS 1
  obtain ⟨supported_by_K_only, hL⟩ := main_inequality_single_point hS 1
  obtain ⟨conditional_weight_function, hP⟩ := main_inequality_finite_point hS 1
  obtain ⟨nat_seq_to_real_seq, hI⟩ := main_inequality_infinite_point hS 1
  obtain ⟨cF, hF⟩ := diophantine_approximation_bounds_6.main_diophantine_inequality_diophantine_approximation_bounds_10 hS
  obtain ⟨c_in_o, hO⟩ := diophantine_approximation_bounds_6.main_sum_bound_theorem hS
  refine ⟨mod_Mprime_lift + supported_by_K_only + conditional_weight_function + nat_seq_to_real_seq + cF + c_in_o + 100 * (supported_by_K_only + conditional_weight_function + nat_seq_to_real_seq + 1) + 10, fun c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ _ e st m l L q₀ N Q _ _ H h_set_eq_singleton
    lo hi hsupp h_weighted_sum_eq hlh analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ hm hQ h_sep hH beta_in_t J k ν hν k_at_least_three h_length_bound_2 diff_helper or_nu1_ne_zero σ' hσ1 h_lo_bound_2 h_last_arg hΛ Z one_point_weighted_sum_probabilistic_independence_bounds D h_valuation_bound_6 coproduct_pair_prop hDz => ?_⟩
  have eval2_homogeneous_scaling_compatible_embedding_lifting := cardinality_and_parameter_bounds (by omega) hR hσ1 beta_in_t h_sep hΛ
  obtain ⟨h_sc_lower_bound, h_product_ge_one, log_height_nonneg, mf_height_exponent_bound, hn, cm_mul_x_le_l⟩ := eval2_homogeneous_scaling_compatible_embedding_lifting
  have h_pow_le_g : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc' =>
    le_trans (pow_le_pow_right₀ h_product_ge_one hc') hG
  have h_sieve_induction : ∀ c' : ℕ, c' ≤ c → sieve_data_structure_multidimensional_sieve c' sc g e st m l L q₀ N Q H := fun c' hc' =>
    condition_monotone_in_c_multidimensional_sieve hc' h_sc_lower_bound h_product_ge_one log_height_nonneg h_set_eq_singleton
  have quadratic_fourier_bound : ∀ c' : ℕ, c' ≤ c → main_hypothesis_bundle_main_sieve_estimate c' sc g := fun c' hc' => main_hypothesis_bundle_main_sieve_estimate.mono hc' hR
  have hM1 : (1 : ℝ) ≤ (Fintype.card σ : ℝ) := by exact_mod_cast Fintype.card_pos
  have h_sigma_fst : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans (by norm_num) k_at_least_three)
  have sigma_le_pow : (σ' : ℝ) ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (σ' : ℝ) = (σ' : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le h_sigma_fst (by norm_num)
  have h_lo_nonneg_2 : (0 : ℝ) < lo := lt_of_lt_of_le zero_lt_one (le_trans h_sigma_fst h_lo_bound_2)
  have h_ratio_nonneg : 0 ≤ hi := le_trans h_lo_nonneg_2.le hlh
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have prop_2 : (1 : ℝ) ≤ Θ ^ (cF + 2) := one_le_pow₀ (by linarith)
  have h_pow_bound_11 : Θ ^ 2 ≤ Θ ^ (cF + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have h_pow_le_pow_15 : Θ ^ cF ≤ Θ ^ (cF + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have h_third_3 : ((100 * (supported_by_K_only + conditional_weight_function + nat_seq_to_real_seq + 1) : ℕ) : ℝ) * Θ ^ (cF + 2) ≤ Θ ^ c :=
    power_bound_K_times_theta (by omega) mf_height_exponent_bound
  have sqrt_card_le : √(Fintype.card σ : ℝ) ≤ (Fintype.card σ : ℝ) := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h_abs_bound_2 : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      norm_from_origin ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) ^ 2 ≤ sum_st_diagonal sc.n st + sc.T⁻¹ := by
    intro u hu
    have h := (hC mod_Mprime_lift le_rfl w sc g (quadratic_fourier_bound mod_Mprime_lift (by omega)) (h_pow_le_g mod_Mprime_lift (by omega)) e st m l L q₀ N Q H
      (h_sieve_induction mod_Mprime_lift (by omega)) J u hu).2.1 Z one_point_weighted_sum_probabilistic_independence_bounds
    rw [pow_one] at h
    linarith [(abs_le.1 h).2]
  constructor
  · exact hO c (by omega) w sc g hR hG e st m l L q₀ N Q H h_set_eq_singleton lo hi hsupp h_weighted_sum_eq hlh analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ hm hQ h_sep hH beta_in_t
      J ν hν k_at_least_three h_length_bound_2 diff_helper or_nu1_ne_zero σ' hσ1 h_lo_bound_2 h_last_arg hΛ Z one_point_weighted_sum_probabilistic_independence_bounds D h_valuation_bound_6 coproduct_pair_prop hDz
  · intro s hs h_sum_bound_5
    have ideal_restriction_norm_bound := hL supported_by_K_only le_rfl w sc g (quadratic_fourier_bound supported_by_K_only (by omega)) (h_pow_le_g supported_by_K_only (by omega)) e st m l L q₀ N Q H (h_sieve_induction supported_by_K_only (by omega))
      lo hi hsupp h_weighted_sum_eq hlh analytic_tangent_kernel_series h_j_le_span sieve_nonzero_cond Θ hm hQ J ν hν k_at_least_three h_length_bound_2 diff_helper σ' hσ1 h_lo_bound_2 h_last_arg (cm_mul_x_le_l supported_by_K_only (by omega)) Z one_point_weighted_sum_probabilistic_independence_bounds (2 + (σ' : ℝ) / sc.T ^ 2)
      (by positivity) s hs h_sum_bound_5 D h_valuation_bound_6 hDz
    rw [pow_one] at ideal_restriction_norm_bound
    have hp : (((s : ℚ), (1 : ℚ)) : ℚ × ℚ) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have bound_monotone_exponent := hF cF le_rfl w sc g (quadratic_fourier_bound cF (by omega)) (h_pow_le_g cF (by omega)) e st m l L q₀ N Q H
      (h_sieve_induction cF (by omega)) lo hi hsupp h_weighted_sum_eq hlh Θ hm hQ h_sep beta_in_t J ν hν k_at_least_three h_length_bound_2 diff_helper (fun u => (or_nu1_ne_zero u).1) σ' hσ1 h_lo_bound_2
      h_last_arg (cm_mul_x_le_l cF (by omega)) Z one_point_weighted_sum_probabilistic_independence_bounds D h_valuation_bound_6 coproduct_pair_prop hDz _ hp
    have hcs := h_abs_bound_2 s hs
    rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure, normed_smul_metric_space.norm_smul_nnreal, normed_smul_metric_space.inner_smul_right_normed_cone_structure]
    push_cast
    have hK : (14 * (supported_by_K_only : ℝ) + 4) * Θ ^ (cF + 2) ≤ Θ ^ c := by
      refine le_trans ?_ h_third_3
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      push_cast
      have : (0 : ℝ) ≤ conditional_weight_function := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ nat_seq_to_real_seq := Nat.cast_nonneg _
      linarith
    refine le_trans (le_of_eq ?_) (key_algebraic_inequality_multidimensional_sieve from_membership h_sigma_fst (by linarith) (by linarith) hM1 (Real.sqrt_nonneg _) sqrt_card_le sigma_le_pow h_ratio_nonneg (Real.sqrt_nonneg _)
      (Nat.cast_nonneg supported_by_K_only) (by positivity) (by positivity) h_pow_bound_11 h_pow_le_pow_15 prop_2 hK bound_monotone_exponent hcs ideal_restriction_norm_bound)
    ring

end spectral_character_approximation.global_zeta_properties
