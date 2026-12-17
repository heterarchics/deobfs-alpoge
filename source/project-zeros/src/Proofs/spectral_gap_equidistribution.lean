module

public import Proofs.sieve_predicate_ops
public import Proofs.predicate_height_bounds
public import Proofs.spectral_gap_lattice_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

def spectral_gap_threshold (sc : sieve_parameter_context) (G M height_cardinality_instances δ δ' e₀ Λ S : ℝ) : ℝ :=
  (Real.sqrt G + ((δ' + zmod_equidistribution_main.sieve_decay_level3 sc) * Real.sqrt M + e₀ + Λ * sqrt_three_tau_power_plus_tau_h (M * (sc.T ^ 4)⁻¹) S)) ^ 2 - G +
    20 * (δ + zmod_equidistribution_main.sieve_decay_level3 sc) * M * height_cardinality_instances

theorem main_equidistribution_existence : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {P : σ → grid_function_type} {q q₂ q'' Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (q'' α)] [∀ α, NeZero (Q α)]
    {R D o δ δ' S Λ e₀ diophantine_approximation_data_diophantine_homogeneous_fraction S₁ radius_val height_cardinality_instances s : ℝ} (v : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))),
    zmod_equidistribution_main.sieve_condition sc → sc.e ≤ (sc.T ^ c)⁻¹ → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ height_cardinality_instances → height_cardinality_instances ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (approx_bound_fn h η P α) (approx_bound_fn h η P α) ≤ height_cardinality_instances ^ 2) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    (∀ α, (q'' α : ℝ) * sc.T ^ 4 ≤ q₂ α) → (∀ α, (q₂ α : ℝ) * sc.T ^ 4 ≤ q α) →
    (∀ α, zc ≤ Real.log (q'' α)) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T) →
    shift_invariance_bounds v R D o → zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) v lo U δ →
    (∀ X : product_finite_type → ∀ α, ZMod (q α), uniform_random_variable X → norm_from_origin (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) →
    (∀ ζ : ∀ α, structure_with_cell_distance_bound w sc (q₂ α) (approx_bound_fn h η P α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
      Le zmod_shift_add v (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (δ' * Real.sqrt (Fintype.card σ))) →
    valuation_ordering_property v S Λ e₀ →
    parameter_constraints_predicate_height_bounds diophantine_approximation_data_diophantine_homogeneous_fraction S₁ radius_val → 1 ≤ s → s ≤ S₁ → Real.log (∏ α, (q α : ℝ)) ≤ s ^ 2 →
    R + 20 * s * (1 + Real.log (s / radius_val)) + 2 ≤ S₁ → D ≤ diophantine_approximation_data_diophantine_homogeneous_fraction / 10 ^ 9 →
    ∃ st : approximation_data_admissible_function_sieve w sc h η P q'' (D + 2 * S₁ ^ 6 * Real.log diophantine_approximation_data_diophantine_homogeneous_fraction) (R + 20 * s * (1 + Real.log (s / radius_val)) + 2)
        (o + 5 * radius_val)
        (Real.sqrt (spectral_gap_threshold sc (∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (approx_bound_fn h η P α) (approx_bound_fn h η P α)) (Fintype.card σ) height_cardinality_instances δ δ'
          e₀ Λ S / Fintype.card σ)),
      st.y = injective_reindex 1 q'' v ∧
        zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) st.y lo (U - 10 * Real.log sc.T) (δ + zmod_equidistribution_main.sieve_decay_level3 sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc σ _ _ _ P q q₂ q'' Q _ _ _ _ R D o δ δ' S Λ e₀ diophantine_approximation_data_diophantine_homogeneous_fraction S₁ radius_val height_cardinality_instances s v hT _hc hSup intro_hypothesis
    hσ sc_reaches_one_le h_le_t_6 hgp hU tail_in_u h_pow_two_t_le_pow_two t_pow_four_bound coeff_complex_height_bound hQ hQl log_height_rational_bound h_threshold_bound_9 v_none_eq_x hle infimum_related_value h_matrix_eq hs1 hsS hH hRS h_last_hyp_2
  have analytic_approx : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have cumulative_implication : 1 ≤ sc.T ^ 4 := one_le_pow₀ analytic_approx
  have hpos : ∀ (r : ℕ) [NeZero r], (0 : ℝ) < r := fun r _ => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne r))
  have h_diff_fourth_pow_bound : ∀ (a b : ℕ) [NeZero a], (a : ℝ) * sc.T ^ 4 ≤ b → Real.log a ≤ Real.log b := fun a b _ hab =>
    Real.log_le_log (hpos a) (le_trans (le_mul_of_one_le_right (hpos a).le cumulative_implication) hab)
  have h_separating : ∀ α, Real.log (q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := h_diff_fourth_pow_bound (q₂ α) (q α) (t_pow_four_bound α)
    linarith [tail_in_u α]
  have log_q''_bound : ∀ α, Real.log (q'' α) ≤ U + 30 * Real.log sc.T := fun α =>
    le_trans (h_diff_fourth_pow_bound (q'' α) (q₂ α) (h_pow_two_t_le_pow_two α)) (h_separating α)
  have zc_le_log_q : ∀ α, zc ≤ Real.log (q₂ α) := fun α => le_trans (coeff_complex_height_bound α) (h_diff_fourth_pow_bound (q'' α) (q₂ α) (h_pow_two_t_le_pow_two α))
  have hcell : ∀ (α : σ) (r : ℕ) [NeZero r], zc ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
      ∃ ζ : structure_with_cell_distance_bound w sc r (approx_bound_fn h η P α), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := fun α r _ h1 h2 =>
    (hSup (P α) (intro_hypothesis α)).2 r h1 h2
  choose h_cell_choice cell_choice using fun α => hcell α (q₂ α) (zc_le_log_q α) (h_separating α)
  choose h_height_fn h_rank_bound_2 using fun α => hcell α (q'' α) (coeff_complex_height_bound α) (log_q''_bound α)
  have hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.field_sieve_data sc (Q α) (approx_bound_fn h η P α)) ∧ Nonempty (w.field_sieve_data sc (Q α) (approx_bound_fn h η P α)) :=
    fun Q _ _ card_lower_bound_5 α =>
      ⟨(hSup (P α) (intro_hypothesis α)).1 (Q α) (card_lower_bound_5 α).1 (card_lower_bound_5 α).2, (hSup (P α) (intro_hypothesis α)).1 (Q α) (card_lower_bound_5 α).1 (card_lower_bound_5 α).2⟩
  obtain ⟨h_lattice_rounding_bound, hdist⟩ := zmod_equidistribution_main.main_lattice_rounding_bound hT hσ sc_reaches_one_le h_le_t_6 (q := q) (D := q₂) (q' := q'') (Q := Q)
    (p := approx_bound_fn h η P) (p' := approx_bound_fn h η P) hgp hgp hU tail_in_u h_pow_two_t_le_pow_two t_pow_four_bound hQ hQl hex v h_threshold_bound_9 v_none_eq_x cell_choice
    (hle h_cell_choice cell_choice) infimum_related_value h_rank_bound_2
  have h_s_one_pos : 0 < S₁ := lt_of_lt_of_le (by norm_num) h_matrix_eq.h_height_lower_bound_2
  have h_delta_2 : 0 < radius_val := lt_of_lt_of_le (one_div_pos.2 h_s_one_pos) h_matrix_eq.delta_lower_bound
  have nonvanishing_log_representation : 0 ≤ Real.log (s / radius_val) :=
    Real.log_nonneg ((one_le_div h_delta_2).2 (le_trans h_matrix_eq.delta_le_one_3 hs1))
  have h_eventually_bound_2 : R ≤ S₁ := by nlinarith
  have w_exists := matrix_word_data.predicate_zmod_transform_bound h_matrix_eq 1 (by simpa using le_trans hs1 hsS) q'' hs1 hsS hH h_eventually_bound_2
    (by simpa using hRS) h_last_hyp_2 log_height_rational_bound
  refine ⟨{ ζ := h_height_fn, good := h_rank_bound_2, y := injective_reindex 1 q'' v, rat := ?_, Z_satisfies_relation := ?_ }, rfl, h_lattice_rounding_bound⟩
  · convert w_exists using 2 <;> first | rfl | (push_cast; ring)
  · intro X hX
    have hd := hdist X hX
    have hcR : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.2 Fintype.card_pos
    have h_e_eq_zero : 0 ≤ spectral_gap_threshold sc (∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (approx_bound_fn h η P α) (approx_bound_fn h η P α)) (Fintype.card σ) height_cardinality_instances δ δ'
        e₀ Λ S := le_trans (sq_nonneg _) hd
    rw [← Real.sqrt_mul (div_nonneg h_e_eq_zero hcR.le), div_mul_cancel₀ _ hcR.ne']
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt hd)

end spectral_character_approximation.main_sieve_estimate
