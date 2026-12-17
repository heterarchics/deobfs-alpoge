module

public import Proofs.iterative_estimate
public import Proofs.iterative_approx_bound
public import Proofs.iterative_approximation_estimates
public import Proofs.approximation_existence_4
public import Proofs.lattice_encoding_bounds
public import Proofs.coefficient_lattice_bounds
public import Proofs.weight_profile_sieve
public import Proofs.upper_bound_rat_estimate
public import Proofs.predicate_height_bounds
public import Proofs.valuation_ordering_property
public import Proofs.approximation_transfer
public import Proofs.zmod_equidistribution_projection
public import Proofs.independent_product_pairing
public import Proofs.sieved_vector_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.Filter

theorem base_case_main_existence_lattice_encoding_matrix_bounds (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C c : ℕ,
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) [NeZero N],
    lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R → ∀ β : ℝ, β ≤ 1 / 20 →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : is_norm_on_R2 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      shift_invariance_bounds y R' D o → valuation_ordering_property y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      lwe_rounding_error_bound sc (fun α : is_norm_on_R2 κ m => (masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc W ((op_a m η (-(kl : ℤ)) α.2).iterative_join h η), (∀ α, approximation_structure_zmod_equidistribution_main (ζ α)) →
        Le zmod_shift_add y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) e₁) →
      ∃ I : weight_structure_sieve_construction_estimates (w := w) sc h η β m (Fin κ) q q₁ (fun α => masked_matrix_lattice_encoding_matrix_bounds η m α.2) (-(kl : ℤ))
          (D + sc.T ^ c) (R' + Θ ^ C) (o + sc.T ^ (-(49 / 50 : ℝ)))
          (Real.sqrt (Fintype.card (is_norm_on_R2 κ m) * (m * (Real.log ε⁻¹ + 2))) + e₁ + e + sieve_decay_power sc 9)
          (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + sieve_decay_power sc 2)
          ((e₁ + e + sieve_decay_power sc 9) / Real.sqrt (Fintype.card (is_norm_on_R2 κ m)))
          (sc.T ^ (1 / 1000 : ℝ)) 2 0,
        I.y = injective_reindex 1 (fun _ => q) y := by
  obtain ⟨a₁, hA₁⟩ := iterative_approximation_estimates.main_iterative_estimate_iterative_approximation_estimates hH
  obtain ⟨a₂, hA₂⟩ := iterative_approximation_estimates.main_lemma_bound_iterative_approximation_estimates hH
  obtain ⟨a₃, dense_in⟩ := iterative_approximation_estimates.main_inductive_step_iterative_approximation_estimates hH
  obtain ⟨a₄, h_kahler_diff⟩ := iterative_approximation_estimates.main_approximation_existence_iterative_approximation_estimates hH
  refine ⟨max (max a₁ a₂) (max a₃ a₄), fun ce hce => ?_⟩
  obtain ⟨C₁, c₁, h₁⟩ := hA₁ ce (by omega)
  obtain ⟨C₂, c₂, h₂⟩ := hA₂ ce (by omega)
  obtain ⟨C₃, c₃, h₃⟩ := dense_in ce (by omega)
  obtain ⟨C₄, c₄, h₄⟩ := h_kahler_diff ce (by omega)
  refine ⟨max (max C₁ C₂) (max C₃ C₄), max (max (max c₁ c₂) (max c₃ c₄)) 4000, ?_⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ hS β hβ W q q₁ _ _ _ h_size_component_2 hqW h_q1_le_q_3 hq₁ y R' D o U δ e₁ Λ e hR' hD0 h_derivative_extension
    ho h_val_zero hδ he₁ he hΛ h_trivial_implies_inclusion extension_defect threshold_bound_indexing_construction log_height_rational_bound infimum_related_value h_valuation_iff bound_monotone_exponent
  have P₁ := h₁ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl uniform_zero_bound N R hS W q q₁ h_size_component_2 hqW h_q1_le_q_3 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 h_derivative_extension ho h_val_zero hδ he₁ he hΛ h_trivial_implies_inclusion extension_defect threshold_bound_indexing_construction log_height_rational_bound infimum_related_value h_valuation_iff bound_monotone_exponent
  have P₂ := h₂ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl uniform_zero_bound N R hS W q q₁ h_size_component_2 hqW h_q1_le_q_3 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 h_derivative_extension ho h_val_zero hδ he₁ he hΛ h_trivial_implies_inclusion extension_defect threshold_bound_indexing_construction log_height_rational_bound infimum_related_value h_valuation_iff bound_monotone_exponent
  have P₃ := h₃ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl uniform_zero_bound N R hS W q q₁ h_size_component_2 hqW h_q1_le_q_3 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 h_derivative_extension ho h_val_zero hδ he₁ he hΛ h_trivial_implies_inclusion extension_defect threshold_bound_indexing_construction log_height_rational_bound infimum_related_value h_valuation_iff bound_monotone_exponent
  have P₄ := h₄ _ _ (by omega) (by omega) B x w sc h η ε Θ m κ kl uniform_zero_bound N R hS W q q₁ h_size_component_2 hqW h_q1_le_q_3 hq₁ y R' D o U δ
    e₁ Λ e hR' hD0 h_derivative_extension ho h_val_zero hδ he₁ he hΛ h_trivial_implies_inclusion extension_defect threshold_bound_indexing_construction log_height_rational_bound infimum_related_value h_valuation_iff bound_monotone_exponent
  have hκ : 0 < κ := by
    rw [hS.kappa_threshold]
    exact Nat.ceil_pos.2 (pow_pos (inv_pos.2 hS.ε_pos) 2)
  have hM : 0 < Real.sqrt (Fintype.card (is_norm_on_R2 κ m)) :=
    Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos_iff.2 ⟨((⟨0, hκ⟩ : Fin κ), (0 : Fin (m + 1)))⟩)
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_Theta]
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have log_bound_26 : 0 ≤ Real.log N :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = κ * (m + 1) := by
    simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
  have h4 : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hc : Θ ^ (4000 : ℝ) ≤ sc.T := by
      have h' : Θ ^ (4000 : ℝ) ≤ Θ ^ ((max (max (max c₁ c₂) (max c₃ c₄)) 4000 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (by exact_mod_cast (le_max_right _ _))
      rw [Real.rpow_natCast] at h'
      exact le_trans h' hS.theta_c_le_t
    calc Θ ^ 4 = (Θ ^ (4000 : ℝ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_mul (by linarith), show (4000 : ℝ) * (1 / 1000) = ((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg h_cast_nonneg_4 _) hc (by norm_num)
  have H_product_rule : Real.log (∏ _α : is_norm_on_R2 κ m, (N : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
    have kappa_le_theta : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_2
    have h_m_le_theta : (m : ℝ) + 1 ≤ 2 * Θ := by linarith [hS.m_le_theta]
    have h3 : 0 ≤ Θ ^ 3 := pow_nonneg h_cast_nonneg_4 3
    calc (κ : ℝ) * (m + 1) * Real.log N ≤ Θ * (2 * Θ) * Θ := by
          apply mul_le_mul _ hS.lattice_norm_exp_bound log_bound_26 (mul_nonneg h_cast_nonneg_4 (by linarith))
          exact mul_le_mul kappa_le_theta h_m_le_theta (by positivity) h_cast_nonneg_4
      _ ≤ Θ ^ 4 := by
          rw [show Θ * (2 * Θ) * Θ = 2 * Θ ^ 3 by ring, show Θ ^ 4 = Θ * Θ ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right (by linarith [hS.hundred_le_Theta]) h3
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := h4
  have h_j_related : valuation_ordering_property (injective_reindex 1 (fun _ : is_norm_on_R2 κ m => q) y) (sc.T ^ (1 / 1000 : ℝ)) 2 0 := by
    have := product_zmod_property (q' := fun _ : is_norm_on_R2 κ m => q) 1 y H_product_rule
    rwa [NNReal.coe_one, mul_one] at this
  refine ⟨{
    h_weight_ineq := fun α j k => coefficient_difference_inequality hS.m_pos α.2 j k
    weight_bound := fun α j k => coefficient_upper_bound_lattice_encoding_matrix_bounds hS.hη (-(kl : ℤ)) m α.2 j k
    support_outside_range := fun α j k hk => coefficient_vanishes_when_not_property hk m α.2 j
    weight_eq_log_growth := fun α j k hk => coefficient_equals_value_when_property (eta_beta_condition_implies_property hS.hη hS.eta_bound hβ hk) m α.2 j
    y := injective_reindex 1 (fun _ : is_norm_on_R2 κ m => q) y
    rat := P₁
    ball_bounds := P₂
    abv := P₃
    upper := fun ζ₁ hG => by
      rw [div_mul_cancel₀ _ hM.ne']
      exact P₄ ζ₁ hG
    mod := h_j_related
    q1_t_pow_le_q := h_q1_le_q_3 }, rfl⟩

end spectral_character_approximation.Base
