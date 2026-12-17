module

public import Proofs.lattice_encoding_bounds
public import Proofs.step_matrix_transform
public import Proofs.coefficient_lattice_bounds
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.predicate_log_transfer
public import Proofs.sieve_truncation_bounds
public import Proofs.lwe_rounding_error_bound
public import Proofs.zmod_equidistribution_projection
public import Proofs.sieve_gauss_sum_distance

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.large_sieve_decoupling

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.Filter spectral_character_approximation.Base

theorem type_1_large_sieve_main (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) [NeZero N],
    lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : is_norm_on_R2 κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      shift_invariance_bounds y R' D o → valuation_ordering_property y S Λ e →
      lwe_rounding_error_bound sc (fun α : is_norm_on_R2 κ m => (scaled_masked_matrix η m α.2).iterative_join h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc W ((mixed_block_matrix kl uniform_zero_bound m α.2).iterative_join h η), (∀ α, approximation_structure_zmod_equidistribution_main (ζ α)) →
        Le zmod_shift_add y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) e₁) →
      valuation_ordering_property (approximation_data_field_sieve_construction.smul 5 (push_product_fst_snd (1 / 5) (fun _ : is_norm_on_R2 κ m => W) y)) (sc.T ^ (1 / 1000 : ℝ)) (5 * Λ + 100) (5 * e) := by
  refine ⟨0, fun ce _ => ⟨0, 4000, fun C c _ hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ H W _ h_size_component_2 _ y R' D o U δ e₁ S Λ e _ _ _ _ _ _ _ _ h_norm_nonzero _ hS _ _ _
    hMod _ _
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) H.hundred_le_Theta
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := H.hundred_le_Theta
  have house_pow_le_pow_house : Θ ^ 4000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_defect_lower_bound hc) H.theta_c_le_t
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := le_trans (by positivity) house_pow_le_pow_house
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_defect_lower_bound) house_pow_le_pow_house
  have key : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 4 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 valuation_subring_integral (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact house_pow_le_pow_house
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have h_w_nonneg_2 : (0 : ℝ) < W := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne W))
  have log_nonneg_9 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h_growth_bound_4 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_w_nonneg_2.le (one_le_pow₀ analytic_approx)) h_size_component_2
  have h_log_bound_27 : Real.log W ≤ Real.log N := Real.log_le_log h_w_nonneg_2 h_growth_bound_4
  have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ Θ * (2 * Θ) := by
    simp only [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hm : (m : ℝ) ≤ Θ := H.m_le_theta
    have hκ : (κ : ℝ) ≤ Θ := H.kappa_le_theta_2
    exact mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have h_summable_norm : (Fintype.card (is_norm_on_R2 κ m) : ℝ) * Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have log_bound_26 : Real.log N ≤ Θ := H.lattice_norm_exp_bound
    calc (Fintype.card (is_norm_on_R2 κ m) : ℝ) * Real.log N ≤ (Θ * (2 * Θ)) * Θ :=
          mul_le_mul hcard log_bound_26 log_nonneg_9 (by positivity)
      _ = Θ ^ 3 * 2 := by ring
      _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Θ ^ 4 := by ring
      _ ≤ _ := key
  have sum_mem_2 : (Fintype.card (is_norm_on_R2 κ m) : ℝ) * Real.log W ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left h_log_bound_27 (Nat.cast_nonneg _)) h_summable_norm
  have h_j_related := predicate_monotone_in_S hMod h_norm_nonzero hS
  have third_component_5 := predicate_transfer_with_log_bound (q' := fun _ : is_norm_on_R2 κ m => W) (θ := 1 / 5)
    (by rw [div_le_one (by norm_num)]; norm_num) h_j_related
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h_summable_norm)
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using sum_mem_2)
  have aeval_homogeneous_scaling_span_integrality_transcendence := smul_preserves_property_predicate_height_bounds 5 third_component_5
  refine monotone_predicate_height_bounds_3 aeval_homogeneous_scaling_span_integrality_transcendence ?_ ?_
  · push_cast
    linarith
  · push_cast
    exact le_rfl

end spectral_character_approximation.Base.large_sieve_decoupling
