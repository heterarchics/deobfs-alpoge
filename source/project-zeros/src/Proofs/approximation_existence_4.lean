module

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
public import Proofs.asymptotic_covering_bound
public import Proofs.base_existence_modulus
public import Proofs.sieve_weight_inequality
public import Proofs.free_lattice_independence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Base.iterative_approximation_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main spectral_character_approximation.sieve_construction_estimates spectral_character_approximation.Filter

theorem main_approximation_existence_iterative_approximation_estimates (hH : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η ε Θ : ℝ) (m κ kl uniform_zero_bound N R : ℕ) [NeZero N],
    lattice_parameter_constraints ce C c B x sc h η ε Θ m κ kl uniform_zero_bound N R →
    ∀ (W q q₁ : ℕ) [NeZero W] [NeZero q] [NeZero q₁], (W : ℝ) * sc.T ^ 10 ≤ N → (q : ℝ) * sc.T ^ 10 ≤ W →
      (q₁ : ℝ) * sc.T ^ 10 ≤ q → (16 / ε) ^ m * sc.T ^ c ≤ q₁ →
    ∀ (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : is_norm_on_R2 κ m => N)) (R' D o U δ e₁ Λ e : ℝ),
      0 ≤ R' → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → R' + o ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      shift_invariance_bounds y R' D o → valuation_ordering_property y (sc.T ^ (1 / 1000 : ℝ)) Λ e →
      lwe_rounding_error_bound sc (fun α : is_norm_on_R2 κ m => (masked_matrix_lattice_encoding_matrix_bounds η m α.2).iterative_join h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc W ((op_a m η (-(kl : ℤ)) α.2).iterative_join h η), (∀ α, approximation_structure_zmod_equidistribution_main (ζ α)) →
        Le zmod_shift_add y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) e₁) →
      ∀ ζ₁ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc q₁ ((op_a m η (-(kl : ℤ)) α.2).iterative_join h η), (∀ α, approximation_structure_zmod_equidistribution_main (ζ₁ α)) →
        Le zmod_shift_add (injective_reindex 1 (fun _ : is_norm_on_R2 κ m => q) y) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ₁ α).toapproximation_data_field_sieve_construction) (e₁ + e + sieve_decay_power sc 9) := by
  obtain ⟨main_approx, hC⟩ := asymptotic_covering_bound.asymptotic_bound_existence_asymptotic_covering_bound hH
  obtain ⟨h_lower_bound_17, hF⟩ := base_modulus_existence.base_existence_large_modulus hH
  refine ⟨max main_approx h_lower_bound_17, fun ce hce => ?_⟩
  obtain ⟨mod_Mprime_lift, hC⟩ := hC ce (le_trans (le_max_left _ _) hce)
  obtain ⟨cF, hF⟩ := hF ce (le_trans (le_max_right _ _) hce)
  refine ⟨0, max (max mod_Mprime_lift cF) 3000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl uniform_zero_bound N R _ hS W q q₁ _ _ _ h_size_component_2 hqW h_q1_le_q_3 hq₁ y R' D o U δ e₁ Λ e h_r_ne_zero hD0 hD1 h_o_nonneg
    h_val_zero hδ he₁ he h_norm_nonzero one_le_lambda extension_defect threshold_bound_indexing_construction log_height_rational_bound infimum_related_value h_valuation_iff hcell ζ₁ hζ₁
  have h_witness_62 : mod_Mprime_lift ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have cumulative_implication : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have h_le_w_2 : (q : ℝ) ≤ W := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) t_plus_s1_ne) hqW
  have h_growth_bound_4 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) t_plus_s1_ne) h_size_component_2
  have h_q1_le_q : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) t_plus_s1_ne) h_q1_le_q_3
  have h_power_bound_2 : (16 / ε) ^ m * sc.T ^ c ≤ W := hq₁.trans (h_q1_le_q.trans h_le_w_2)
  have w_le_n : W ≤ N := by exact_mod_cast h_growth_bound_4
  obtain ⟨ζ, hζ⟩ := hC C c h_witness_62 B x w sc h η ε Θ m κ kl uniform_zero_bound N R hS W h_power_bound_2 w_le_n
  obtain ⟨Q, h_q_ne_bot, subgroup_le, pair_second_component, left_kernel_of_one_minus_eps⟩ := hF C c hcF B x w sc h η ε Θ m κ kl uniform_zero_bound N R hS W h_growth_bound_4
  haveI : NeZero Q := h_q_ne_bot
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hS.hundred_le_Theta
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_theta_ge_100
  have house_pow_le_pow_house : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_defect_lower_bound hc3) hS.theta_c_le_t
  have divisibility : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 3 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 valuation_subring_integral.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact house_pow_le_pow_house
  have h_m_le_theta : (m : ℝ) ≤ Θ := hS.m_le_theta
  have kappa_le_theta : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_2
  have kappa_pos : 0 < κ := by
    rw [hS.kappa_threshold]; exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
  have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) = κ * (m + 1) := by
    simp only [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have omega1_relation : (0 : ℝ) < Fintype.card (is_norm_on_R2 κ m) := by
    rw [hcard]; have : (0 : ℝ) < κ := by exact_mod_cast kappa_pos
    positivity
  have hσ : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hcard]
    refine le_trans ?_ divisibility
    have : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul kappa_le_theta (by linarith) (by linarith) (by linarith)
    nlinarith
  have padic_val_bound := leq_projection_error_bound (q' := fun _ : is_norm_on_R2 κ m => q) (q₁' := fun _ : is_norm_on_R2 κ m => q₁) y
    (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (hcell ζ hζ) infimum_related_value hS.main_hypothesis_implies_conclusion_main_hypothesis_bundle hσ (fun _ => h_size_component_2) (fun _ => h_q1_le_q_3)
    (fun _ => le_trans h_q1_le_q_3 h_le_w_2)
  have h_q_witness : (q₁ : ℝ) * sc.T ^ 4 ≤ W :=
    le_trans (mul_le_mul_of_nonneg_left cumulative_implication (Nat.cast_nonneg _)) (le_trans h_q1_le_q_3 h_le_w_2)
  have box_extension_bound := multi_dim_equipollide_bound (q := fun _ : is_norm_on_R2 κ m => W) (q' := fun _ : is_norm_on_R2 κ m => q₁)
    (Q := fun _ : is_norm_on_R2 κ m => Q) (a := fun α : is_norm_on_R2 κ m => (op_a m η (-(kl : ℤ)) α.2).iterative_join h η)
    (fun _ => h_q_witness) (fun _ => subgroup_le) (fun _ => pair_second_component) hS.main_hypothesis_implies_conclusion_main_hypothesis_bundle hσ (fun α => (left_kernel_of_one_minus_eps α).some) hζ hζ₁
  have h3 := le_approximate_triangle_y padic_val_bound box_extension_bound
  have h_sum_bound_3 := sieve_weight_bound.sieve_weight_inequality hS.main_hypothesis_implies_conclusion_main_hypothesis_bundle omega1_relation.le hσ h_norm_nonzero one_le_lambda
  exact le_monotone_in_delta h3 (by linarith)

end spectral_character_approximation.Base.iterative_approximation_estimates
