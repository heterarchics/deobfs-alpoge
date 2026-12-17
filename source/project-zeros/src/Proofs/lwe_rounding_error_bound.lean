module

public import Proofs.lwe_rounding_error
public import Proofs.empty_placeholder
public import Proofs.shear_matrix_equidistribution
public import Proofs.free_lattice_independence
public import Proofs.tower_map_additivity
public import Proofs.clipping_lemma
public import Proofs.sieve_zeta_extension
public import Proofs.zmod_equidistribution
public import Proofs.weighted_integral_sum_proximity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.weighted_integral_sum_proximity

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

private theorem truncation_step_exists_c : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0},
    sieve_condition sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → θ ≤ 1 →
    0 ≤ lo → lo + (c + 30) * Real.log sc.T ≤ U → ∀ (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))),
    (∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.field_sieve_data sc (Q α) (p α)) ∧ Nonempty (w.field_sieve_data sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.field_sieve_data sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ)))) →
    (∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : structure_with_cell_distance_bound w sc q' (fun m μ => min (p α m μ) θ), approximation_structure_zmod_equidistribution_main ζ) →
    lwe_rounding_error_bound sc p y lo U δ →
    lwe_rounding_error_bound sc (fun α m μ => p α m μ - θ) (scale_tower θ y) lo (U - 10 * Real.log sc.T) (δ + 2 * sieve_decay_power sc 4 + 2 * sieve_decay_power sc 1) := by
  obtain ⟨c₀, hc₀⟩ := clipping_lemma
  refine ⟨c₀, ?_⟩
  intro w sc σ _ _ q _ p lo U δ θ hT hσ hU hθ h_lo_nonneg_2 hlo y hex hcell h
  intro Q _ hQ hQl J'
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_q_plus_one_bound : ∀ α, (1 : ℝ) ≤ Q α := fun α => by
    have := Nat.pos_of_ne_zero (NeZero.ne (Q α)); exact_mod_cast this
  have integral_valued_implies_bounded_denominator : ∀ α, (1 : ℝ) ≤ q α := fun α => by
    have := Nat.pos_of_ne_zero (NeZero.ne (q α)); exact_mod_cast this
  have infimum_related_value := fun α => exists_divisor_with_log_bounds (c₀ := c₀) hT.1 h_lo_nonneg_2 hlo
    (Nat.pos_of_ne_zero (NeZero.ne (Q α))) (hQl α).2
  choose q' Q₀ q_ne_zero_6 hdvd le_ceil_2 h_ceil_le_two_x q_prime_eq q_ge_four hq_prime_2 using infimum_related_value
  have q_le_q0_2 : ∀ α, (Q α : ℝ) ≤ Q₀ α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [h_q_plus_one_bound α]) (one_le_pow₀ analytic_approx)) (q_ge_four α)
  have h_order_preserving : ∀ α, (1 : ℝ) ≤ Q₀ α := fun α => (h_q_plus_one_bound α).trans (q_le_q0_2 α)
  haveI : ∀ α, NeZero (q' α) := fun α => ⟨Nat.pos_iff_ne_zero.1 (q_ne_zero_6 α)⟩
  haveI : ∀ α, NeZero (Q₀ α) := fun α => ⟨by have := h_order_preserving α; intro h0; rw [h0] at this; norm_num at this⟩
  set reindexed_Q : σ → ℕ := fun α => ⌈(Q₀ α : ℝ) * sc.T ^ 10⌉₊ with h_galois_stabilizer
  have hQb := fun α => ceil_power_log_bound (h_order_preserving α) analytic_approx 10
  have galois_stab_bound : ∀ α, (1 : ℝ) ≤ reindexed_Q α := fun α =>
    le_trans (one_le_mul_of_one_le_of_one_le (h_order_preserving α) (one_le_pow₀ analytic_approx)) (hQb α).1
  haveI : ∀ α, NeZero (reindexed_Q α) := fun α => ⟨by have := galois_stab_bound α; intro h0; rw [h0] at this; norm_num at this⟩
  set matrix_auxiliary_linear_relation_existence : σ → ℕ := fun α => ⌈(reindexed_Q α : ℝ) * sc.T ^ 10⌉₊ with h_matrix_def
  have card_lower_bound_5 := fun α => ceil_power_log_bound (galois_stab_bound α) analytic_approx 10
  have size_bound_2 : ∀ α, (1 : ℝ) ≤ matrix_auxiliary_linear_relation_existence α := fun α =>
    le_trans (one_le_mul_of_one_le_of_one_le (galois_stab_bound α) (one_le_pow₀ analytic_approx)) (card_lower_bound_5 α).1
  haveI : ∀ α, NeZero (matrix_auxiliary_linear_relation_existence α) := fun α => ⟨by have := size_bound_2 α; intro h0; rw [h0] at this; norm_num at this⟩
  have h_log_eq : ∀ α, lo ≤ Real.log (Q α) := fun α => (hQl α).1
  have h_log_nonneg_7 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α =>
    (h_log_eq α).trans (Real.log_le_log (by linarith [h_q_plus_one_bound α]) (q_le_q0_2 α))
  have submodule_vanishing : ∀ α, (Q₀ α : ℝ) ≤ reindexed_Q α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [h_order_preserving α]) (one_le_pow₀ analytic_approx)) (hQb α).1
  have h_galois_stabilizer_le : ∀ α, (reindexed_Q α : ℝ) ≤ matrix_auxiliary_linear_relation_existence α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [galois_stab_bound α]) (one_le_pow₀ analytic_approx)) (card_lower_bound_5 α).1
  have h_log_lower_bound_5 : ∀ α, lo ≤ Real.log (reindexed_Q α) := fun α =>
    (h_log_nonneg_7 α).trans (Real.log_le_log (by linarith [h_order_preserving α]) (submodule_vanishing α))
  have h_log_linear_relation : ∀ α, lo ≤ Real.log (matrix_auxiliary_linear_relation_existence α) := fun α =>
    (h_log_lower_bound_5 α).trans (Real.log_le_log (by linarith [galois_stab_bound α]) (h_galois_stabilizer_le α))
  have complexification_tensor_lift : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le valuation_subring_integral]
    refine le_trans (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)) (le_trans ?_ hT.1)
    exact le_trans (by norm_num : (3 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have eighth_arg : lo + 1 ≤ U + 30 * Real.log sc.T := by
    have := mul_nonneg (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ c₀) hL
    nlinarith
  have h_log_bound_29 : ∀ α, Real.log (reindexed_Q α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := (hQb α).2; have := hq_prime_2 α; push_cast at *; linarith
  have log_aux_bound : ∀ α, Real.log (matrix_auxiliary_linear_relation_existence α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := (card_lower_bound_5 α).2; have := (hQb α).2; have := hq_prime_2 α; push_cast at *; linarith
  have h_mem_3 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α := hQ
  have h_q_times_t_pow : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (h_mem_3 α).trans (q_le_q0_2 α)
  have h_q_t_bound_2 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ reindexed_Q α := fun α => (h_q_times_t_pow α).trans (submodule_vanishing α)
  have two_le_q : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ matrix_auxiliary_linear_relation_existence α := fun α => (h_q_t_bound_2 α).trans (h_galois_stabilizer_le α)
  have e0 := hex Q₀ h_q_times_t_pow (fun α => ⟨h_log_nonneg_7 α, by linarith [hq_prime_2 α]⟩)
  have matrix_dim := hex reindexed_Q h_q_t_bound_2 (fun α => ⟨h_log_lower_bound_5 α, h_log_bound_29 α⟩)
  have e2 := hex matrix_auxiliary_linear_relation_existence two_le_q (fun α => ⟨h_log_linear_relation α, log_aux_bound α⟩)
  have J₀ : ∀ α, w.field_sieve_data sc (Q₀ α) (p α) := fun α => Classical.choice (e0 α).1
  have J₀' : ∀ α, w.field_sieve_data sc (Q₀ α) (fun m μ => p α m μ - θ) := fun α => Classical.choice (e0 α).2.2.1
  have log_upper_bound_6 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [hq_prime_2 α]
  have h_k_g_snd : ∀ α, corner_distance_structure (scale_tower θ (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (J₀' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction (sieve_decay_power sc 4) := fun α => by
    obtain ⟨h_cell_distance_bound, -, hbound_2⟩ := exists_zeta_with_given_properties hT (log_upper_bound_6 α) (Classical.choice (e0 α).2.2.2)
    exact hc₀ hT hθ (hdvd α) (q_prime_eq α) (by push_cast; exact (hQb α).1) (by linarith [h_log_bound_29 α])
      (matrix_dim α).1 (matrix_dim α).2.1 (matrix_dim α).2.2.1 (hcell (q' α) (le_ceil_2 α) (by linarith [h_ceil_le_two_x α, eighth_arg]) α)
      (Q₂ := matrix_auxiliary_linear_relation_existence α) (by push_cast; exact (card_lower_bound_5 α).1) (by linarith [log_aux_bound α]) (e2 α).1 (e2 α).2.1
      (matrix_dim α).2.2.2 ⟨h_cell_distance_bound, hbound_2⟩ (e0 α).2.1 (J₀ α) (J₀' α)
  have eval_rename_sum_inr_eq_aeval_map : 0 ≤ sieve_decay_power sc 4 := Real.rpow_nonneg (le_of_lt valuation_subring_integral) _
  have h₀ := le_approximate_triangle (le_truncation (h Q₀ h_q_times_t_pow (fun α => ⟨h_log_nonneg_7 α, by linarith [hq_prime_2 α]⟩) J₀) θ)
    (shifted_product_proximity eval_rename_sum_inr_eq_aeval_map J₀ J₀' h_k_g_snd)
  have h₀' : Le zmod_shift_add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (scale_tower θ y)
      ((δ + 2 * sieve_decay_power sc 4) * √(Fintype.card σ)) := le_monotone_in_delta h₀ (le_of_eq (by ring))
  have hq4 : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) (by linarith [integral_valued_implies_bounded_denominator α])) (h_mem_3 α)
  refine le_monotone_in_delta (action_transfer_le_property hT hσ (scale_tower θ y) log_upper_bound_6 J₀' h₀' hq4 q_ge_four J') (le_of_eq ?_)
  ring

theorem smul_preserves (hT : sieve_condition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (c : ℝ≥0) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.field_sieve_data sc (Q α) (p α)))
    (h : lwe_rounding_error_bound sc p y lo U δ) :
    lwe_rounding_error_bound sc (fun α => c • p α) (approximation_data_field_sieve_construction.smul c y) lo U (c * δ + (1 + c) * sieve_decay_power sc 1) := by
  intro Q _ hQ hQl J'
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have nonvanishing_log_representation : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have J : ∀ α, w.field_sieve_data sc (Q α) (p α) := fun α =>
    Classical.choice (hex Q hQ (fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩) α)
  have h1 := smul_le_mono (h Q hQ hQl J) c
  have h2 := le_approximate_triangle h1 (smul_pair_proximity c J J')
  refine le_monotone_in_delta h2 ?_
  have hs := sixty_times_sqrt_eT_bound hT
  have hc : (0 : ℝ) ≤ c := c.2
  have hq : (0 : ℝ) ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (mul_nonneg (le_of_lt sc.chain_edge_lengths_positive) (by linarith))]
  have key : 2 * ((1 + (c : ℝ)) * (10 * √(sc.e * sc.T))) ≤ (1 + c) * sieve_decay_power sc 1 := by nlinarith [Real.sqrt_nonneg (sc.e * sc.T)]
  nlinarith [mul_le_mul_of_nonneg_right key hq]

theorem compose_preserves_zmod_equidistribution_main {Θ : Type} [Fintype Θ] (ρ : ℝ≥0) (φ : (∀ α, ZMod (q α)) → Θ)
    (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) (h : lwe_rounding_error_bound sc p y lo U δ) : lwe_rounding_error_bound sc p (perturbed_element_construction ρ φ y) lo U δ := by
  intro Q _ hQ hQl J
  have h1 := le_monotone_under_add_right (h Q hQ hQl J) (perturbed_element_construction ρ φ (zero_2 : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))))
  refine ⟨h1.1, fun A X h_mul_le_16 => ?_⟩
  have h2 := h1.2 A X h_mul_le_16
  simpa [matrix_word_data.add, approximation_data_field_sieve_construction.cycle_add, perturbed_element_construction, matrix_word_data.zero_2, normed_smul_metric_space.midpoint_zero_left] using h2

theorem add_preserves_zmod_equidistribution_main (hT : sieve_condition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {p' : σ → ℕ → ℝ → ℝ≥0} {δ' : ℝ}
    (y y' : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.field_sieve_data sc (Q α) (p α)) ∧
        Nonempty (w.field_sieve_data sc (Q α) (p' α)))
    (h : lwe_rounding_error_bound sc p y lo U δ) (h' : lwe_rounding_error_bound sc p' y' lo U δ') :
    lwe_rounding_error_bound sc (p + p') (add y y') lo U (δ + δ' + sieve_decay_power sc 1) := by
  intro Q _ hQ hQl h_approx_field
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have nonvanishing_log_representation : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have log_q_bounds : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T :=
    fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩
  have J : ∀ α, w.field_sieve_data sc (Q α) (p α) := fun α => Classical.choice (hex Q hQ log_q_bounds α).1
  have J' : ∀ α, w.field_sieve_data sc (Q α) (p' α) := fun α => Classical.choice (hex Q hQ log_q_bounds α).2
  have h1 := le_additivity (h Q hQ hQl J) (h' Q hQ hQl J')
  have h2 := le_approximate_triangle h1 (add_pair_proximity J J' h_approx_field)
  refine le_monotone_in_delta h2 ?_
  have hs := sixty_times_sqrt_eT_bound hT
  have hq : (0 : ℝ) ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (mul_nonneg (le_of_lt sc.chain_edge_lengths_positive) (by linarith))]
  have key : 2 * (30 * √(sc.e * sc.T)) ≤ sieve_decay_power sc 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right key hq]

theorem truncation_step2_exists_c : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0},
    sieve_condition sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → θ ≤ 1 →
    lo + (c + 30) * Real.log sc.T ≤ U → ((c : ℝ) + 30) * Real.log sc.T ≤ U → ∀ (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))),
    (∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.field_sieve_data sc (Q α) (p α)) ∧ Nonempty (w.field_sieve_data sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.field_sieve_data sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ)))) →
    (∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : structure_with_cell_distance_bound w sc q' (fun m μ => min (p α m μ) θ), approximation_structure_zmod_equidistribution_main ζ) →
    lwe_rounding_error_bound sc p y lo U δ →
    lwe_rounding_error_bound sc (fun α m μ => p α m μ - θ) (scale_tower θ y) lo (U - 10 * Real.log sc.T) (δ + 3 * sieve_decay_power sc 4) := by
  obtain ⟨c, hc⟩ := truncation_step_exists_c
  refine ⟨c, ?_⟩

  intro w sc σ _ _ q _ p lo U δ θ hT hσ hU hθ hlo hcU y hex hcell h
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num)) hT.1)
  have h_log_ratio : lo ≤ max lo 0 := le_max_left _ _
  have h0 : 0 ≤ max lo 0 := le_max_right _ _
  have h_log_bound_30 : max lo 0 + (c + 30) * Real.log sc.T ≤ U := by
    rcases max_cases lo 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  have hex' : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, max lo 0 ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.field_sieve_data sc (Q α) (p α)) ∧ Nonempty (w.field_sieve_data sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.field_sieve_data sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) :=
    fun Q _ hQ hQl => hex Q hQ fun α => ⟨h_log_ratio.trans (hQl α).1, (hQl α).2⟩
  have card_bound_4 : ∀ (q' : ℕ) [NeZero q'], max lo 0 ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : structure_with_cell_distance_bound w sc q' (fun m μ => min (p α m μ) θ), approximation_structure_zmod_equidistribution_main ζ :=
    fun q' _ h1 h2 => hcell q' (h_log_ratio.trans h1) h2
  have h' : lwe_rounding_error_bound sc p y (max lo 0) U δ :=
    fun Q _ hQ hQl J => h Q hQ (fun α => ⟨h_log_ratio.trans (hQl α).1, (hQl α).2⟩) J
  intro Q _ hQ hQl J'
  have log_q_bounds : ∀ α, max lo 0 ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T := fun α => by
    have h_q_plus_one_bound : (1 : ℝ) ≤ Q α := by
      have := Nat.pos_of_ne_zero (NeZero.ne (Q α)); exact_mod_cast this
    exact ⟨max_le (hQl α).1 (Real.log_nonneg h_q_plus_one_bound), (hQl α).2⟩
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have pow_k_eq_16 : (16 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have hx : (2 : ℝ) ≤ sc.T ^ (26 / 81 : ℝ) := by
    by_contra hlt
    push_neg at hlt
    have h4 : (sc.T ^ (26 / 81 : ℝ)) ^ 4 < 2 ^ 4 :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg (le_of_lt valuation_subring_integral) _) (by norm_num)
    have h5 : (sc.T ^ (26 / 81 : ℝ)) ^ 4 = sc.T ^ (104 / 81 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt valuation_subring_integral)]; norm_num
    have reduction_coordinate_height_dichotomy : sc.T ≤ sc.T ^ (104 / 81 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 : ℝ) ≤ 104 / 81 by norm_num)
      simpa using this
    rw [h5] at h4
    linarith
  have one_minus_s_sq : 2 * sieve_decay_power sc 1 ≤ sieve_decay_power sc 4 := by
    have hsplit : sieve_decay_power sc 4 = sieve_decay_power sc 1 * sc.T ^ (26 / 81 : ℝ) := by
      unfold sieve_decay_power
      rw [← Real.rpow_add valuation_subring_integral]; norm_num
    have he : 0 ≤ sieve_decay_power sc 1 := Real.rpow_nonneg (le_of_lt valuation_subring_integral) _
    rw [hsplit]; nlinarith
  refine le_monotone_in_delta (hc hT hσ hU hθ h0 h_log_bound_30 y hex' card_bound_4 h' Q hQ log_q_bounds J') ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end spectral_character_approximation.zmod_equidistribution_main
