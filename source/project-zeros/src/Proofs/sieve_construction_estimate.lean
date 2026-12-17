module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.scaled_box_rescaling
public import Proofs.capped_linear_profile
public import Proofs.asymptotic_bound_threshold
public import Proofs.exponential_gap_uniform_bound
public import Proofs.main_existence_framework
public import Proofs.monotone_sieve_existence
public import Proofs.asymptotic_bound_existence
public import Proofs.existence_threshold_main
public import Proofs.admissible_function_sieve
public import Proofs.free_lattice_independence
public import Proofs.predicate_height_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

theorem main_existence_theorem_sieve_construction_estimates_2 (hH : uniform_nonempty_property) : ∃ (h_threshold : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ cost_structure h_cost em : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → threshold_conditions c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 0 < β → β ≤ 1 / 500 →
    0 < η → η ≤ 1 / 10000 → 1 ≤ r → exponential_growth_condition η m g → (∀ α k, exp_approximation_condition η β k → r ≤ g α k) → k₀ ≤ 0 → (m : ℝ) ≤ sc.n →
    Real.exp (-(k₀ * η)) ≤ Θ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁ → Real.log q ≤ Θ →
    1 ≤ R → R ≤ Θ → Nonempty σ₀ → (r : ℝ) ≤ sc.n → cost_structure = sc.T ^ (1 / 1000 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ δ₁ → 0 ≤ em → 0 ≤ h_cost → 0 ≤ e → e ≤ 1 → h_cost ≤ sc.T ^ (1 / 100 : ℝ) →
    solution_data_structure_sieve_construction_estimates w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => subtract_threshold_sieve_construction_estimates (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2) (1 / 2))
      (fun α => exponential_decay_weight r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ cost_structure h_cost em →
    ∃ S : weight_structure_sieve_construction_estimates w sc h η β r σ₀ q q₁ (fun α => capped_linear_profile r (g α.1) α.2) k₀ (10 * (D + sc.T ^ c))
        (10 * R + Θ ^ C) (10 * o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((r + 1) * Fintype.card (σ₀ × Fin (r + 1)))) (3 * sc.n * Real.log sc.Y) (U - C * r - c * Real.log sc.T)
        (10 * δ + zmod_equidistribution_main.sieve_decay_power sc 9) (C * δ₁ + C * em + zmod_equidistribution_main.sieve_decay_power sc 9) cost_structure (10 * h_cost + 300) (10 * em),
      ∃ ζ : ∀ α : σ₀ × Fin (r + 1), structure_with_cell_distance_bound w sc q ((capped_linear_profile r (g α.1) α.2).iterative_join h η),
        (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) ∧
        corner_distance_structure S.y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)
          ((10 * e + zmod_equidistribution_main.sieve_decay_power sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨param_zero, C₁, h₁⟩ := main_existence_framework_2.asymptotic_bound_under_hH hH
  obtain ⟨term_coxbla, C₂, h₂⟩ := main_existence_framework_2.sqrt_card_bound hH
  obtain ⟨h_composition, h₃⟩ := main_existence_framework_2.main_existence_theorem_main_existence_framework_3_2 hH
  obtain ⟨h_main_exists, C₄, h₄⟩ := main_existence_framework_2.main_existence_theorem_main_existence_framework_3_3 hH
  obtain ⟨h_sieve_param, C₅, h₅⟩ := main_existence_framework_2.asymptotic_le_bound_existence hH
  obtain ⟨h_bij_pairing, h₆⟩ := main_existence_framework_2.existence_of_threshold_bijective_pairing_existence hH
  refine ⟨param_zero + term_coxbla + h_composition + h_main_exists + h_sieve_param + h_bij_pairing, max (max C₁ C₂) (max (max C₄ C₅) 1), le_trans (le_max_right _ _) (le_max_right _ _), fun ce hce => ?_⟩
  obtain ⟨c₁, k₁⟩ := h₁ ce (by omega)
  obtain ⟨c₂, k₂⟩ := h₂ ce (by omega)
  obtain ⟨c₃, k₃⟩ := h₃ ce (by omega)
  obtain ⟨c₄, k₄⟩ := h₄ ce (by omega)
  obtain ⟨h_witness_20, h5_witness⟩ := h₅ ce (by omega)
  obtain ⟨c₆, h_coord_height⟩ := h₆ ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_witness_20 + c₆, ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ cost_structure h_cost em hS hSt hβ hβ' hη eta_bound hr not_indep_x h_ball_bound_2 hk
    hm exp_nilpotent_intertiner hq₁ h_main_implication_3 hlq hR₁ hR kernel_nonzero_2 hrn local_smoothness h_eventually hD h_basic_proj ho hδ hU₁ hU₂ hδ₁ hem le_max_left_2 he₀ he₁ hΛ Y
  have H : main_existence_framework_2.hypotheses ce (c₁ + c₂ + c₃ + c₄ + h_witness_20 + c₆) Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ cost_structure h_cost em :=
    ⟨hS, hSt, hβ, hβ', hη, eta_bound, hr, not_indep_x, h_ball_bound_2, hk, hm, exp_nilpotent_intertiner, hq₁, h_main_implication_3, hlq, hR₁, hR, kernel_nonzero_2, hrn, local_smoothness, h_eventually, hD, h_basic_proj,
      ho, hδ, hU₁, hU₂, hδ₁, hem, le_max_left_2, he₀, he₁, hΛ⟩
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hSt.ge
  have hC₁ : C₁ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂ : C₂ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_transfer_bound : C₄ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have obtain_cover : C₅ ≤ max (max C₁ C₂) (max (max C₄ C₅) 1) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨ζ, hζ, box_extension_bound⟩ := k₃ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y
  refine ⟨{
    h_weight_ineq := fun α j k => main_existence_framework_2.capped_profile_difference_lower_bound r hr (g α.1) α.2 j k
    weight_bound := fun α j k => main_existence_framework_2.capped_profile_bounded_by_op_a r hη k₀ (g α.1) (fun k hk => not_indep_x.2 α.1 k hk) α.2 j k
    support_outside_range := fun α j k hk => main_existence_framework_2.capped_profile_vanishes_outside_range r (g α.1) (fun k hk => not_indep_x.2 α.1 k hk) α.2 j k hk
    weight_eq_log_growth := fun α j k hk => main_existence_framework_2.capped_profile_equals_linear_decay_when_uncapped r hr (g α.1) α.2 j k (h_ball_bound_2 α.1 k hk)
    y := main_existence_framework_2.scaled_box_rescaling q₁ Y.y
    rat := matrix_word_data.predicate_monotone_upper_predicate_height_bounds (k₁ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y)
      (by have := Real.rpow_le_rpow_of_exponent_le hΘ hC₁; linarith) le_rfl le_rfl
    ball_bounds := le_trans (k₂ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y)
      (mul_le_mul_of_nonneg_right hC₂ (Real.sqrt_nonneg _))
    abv := spectral_character_approximation.canonical_submodule_pair.mono_in_U_delta (by
        have := mul_le_mul_of_nonneg_right h_transfer_bound (Nat.cast_nonneg (α := ℝ) r)
        linarith) le_rfl
      (k₄ _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y)
    upper := fun ζ₁ hζ₁ => matrix_word_data.le_monotone_in_delta
      (h5_witness _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y ζ₁ hζ₁) (by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        have h₁' := mul_le_mul_of_nonneg_right obtain_cover hδ₁
        have h₂' := mul_le_mul_of_nonneg_right obtain_cover hem
        linarith)
    mod := h_coord_height _ (by omega) Θ B x w sc h η β m r σ₀ g q q₁ k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y
    q1_t_pow_le_q := hq₁ }, ζ, hζ, box_extension_bound⟩

end spectral_character_approximation.sieve_construction_estimates
