module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.asymptotic_bijective_bound
public import Proofs.sqrt_cardinality_bound
public import Proofs.bijective_pairing_existence
public import Proofs.lwe_rounding_error_bound_2
public import Proofs.bijective_pairing_sieve
public import Proofs.bijective_pairing_threshold
public import Proofs.free_lattice_independence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

theorem main_composition_existence_with_adjusted_bounds (hH : uniform_nonempty_property) : ∃ (h_threshold : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → grid_function_type)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ cost_structure h_cost em : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → threshold_conditions c Θ sc h η (Fintype.card σ) → (m : ℝ) ≤ sc.n → (r : ℝ) ≤ sc.n →
    (∀ α, (a α).valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η)) → (∀ α, (b α).valid_encoding_structure_conditional_midpoint_protocol r k₀ ⌈Real.log 2 / η⌉) → k₀ ≤ 0 →
    Real.exp (-(k₀ * η)) ≤ Θ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q₂ : ℝ) * sc.T ^ 10 ≤ q →
    (q₁' : ℝ) * sc.T ^ 10 ≤ q₁ → (q₁' : ℝ) * sc.T ^ 10 ≤ q₂ → (q₃ : ℝ) * sc.T ^ 10 ≤ q₁' → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃ →
    Real.log q ≤ Θ → 1 ≤ R → R ≤ Θ → Nonempty σ → 0 ≤ D → D ≤ h * sc.T → cost_structure = sc.T ^ (1 / 1000 : ℝ) → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ δ₁ → 0 ≤ em → 0 ≤ h_cost → 0 ≤ e → e ≤ 1 → h_cost ≤ sc.T ^ (1 / 100 : ℝ) →
    solution_data_structure_sieve_construction_estimates w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ cost_structure h_cost em →
    Nonempty (filtering_conditions w sc h η σ q q₂ q₃ a b (1 / 2) (1 / 2) (D + sc.T ^ c) (R + Θ ^ C)
      (o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((m + 1) * Fintype.card σ)) (e + zmod_equidistribution_main.sieve_decay_power sc 9) (3 * sc.n * Real.log sc.Y) (U - c * Real.log sc.T) (δ + zmod_equidistribution_main.sieve_decay_power sc 9)
      (C * δ₁ + C * em + zmod_equidistribution_main.sieve_decay_power sc 9) cost_structure (h_cost + 20) em) := by
  obtain ⟨param_zero, C₁, h₁⟩ := bijective_pairing_existence.asymptotic_bound_under_hH hH
  obtain ⟨term_coxbla, C₂, h₂⟩ := bijective_pairing_existence.sqrt_card_bound hH
  obtain ⟨h_composition, h₃⟩ := bijective_pairing_existence.main_existence_theorem_main_existence_framework_3_2 hH
  obtain ⟨h_main_exists, h₄⟩ := bijective_pairing_existence.main_existence_theorem_main_existence_framework_3_3 hH
  obtain ⟨h_sieve_param, C₅, h₅⟩ := bijective_pairing_existence.asymptotic_le_bound_existence hH
  obtain ⟨h_bij_pairing, h₆⟩ := bijective_pairing_existence.existence_of_threshold_bijective_pairing_existence hH
  refine ⟨param_zero + term_coxbla + h_composition + h_main_exists + h_sieve_param + h_bij_pairing, max (max C₁ C₅) (max C₂ 1), (le_max_right C₂ 1).trans (le_max_right _ _), fun ce hce => ?_⟩
  obtain ⟨c₁, k₁⟩ := h₁ ce (by omega)
  obtain ⟨c₂, k₂⟩ := h₂ ce (by omega)
  obtain ⟨c₃, k₃⟩ := h₃ ce (by omega)
  obtain ⟨c₄, k₄⟩ := h₄ ce (by omega)
  obtain ⟨h_witness_20, h5_witness⟩ := h₅ ce (by omega)
  obtain ⟨c₆, h_coord_height⟩ := h₆ ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_witness_20 + c₆, ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ cost_structure h_cost em
    x1 c0_prime_bound n0_times_c0_cubed_bound delta_le_v0_times_two_pow_T n_is_positive_choice_cardinality_bounds n_le_T_choice_cardinality_bounds_3 bound_256C_h_le_C0_v0_2T bound_512C_sq_le_C0 bound_256C_sq_x_beta_le_C0prime bound_C0_C0prime_beta_times_n_le_D bound_3T_pow_C2_le_2_l1 bound_card_terms_times_2_l1_le_v bound_2_3T4_C2_times_2_l1_le_v bound_C2_v0_le_v bound_C2_v_le_2_T triple_T_pow_C2_le_sum_term bound_W0_times_le_v bound_2_3T4_C2_times_le_v ceil_t_pow_le_T sq_ceil_t_pow_le_z_pow_e_prime C3_le_z_choice_cardinality_bounds_3 log2T_plus2_pow_C3_le_lam_choice_cardinality_bounds_3 C3_mul_n_plus_log2T_sq_le_kt W3_pow2w_le_v pow_T_half_mul_T_powC3_le_v C3_mul_v0_le_v z2_lam_v_le_2T two_le_ceil_t_pow tuple_element h_tuple_2 h_one_le_cube tuple_field_16 Y
  have H : bijective_pairing_existence.hypotheses ce (c₁ + c₂ + c₃ + c₄ + h_witness_20 + c₆) Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁
      cost_structure h_cost em :=
    ⟨x1, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T, n_is_positive_choice_cardinality_bounds, n_le_T_choice_cardinality_bounds_3, bound_256C_h_le_C0_v0_2T, bound_512C_sq_le_C0, bound_256C_sq_x_beta_le_C0prime, bound_C0_C0prime_beta_times_n_le_D, bound_3T_pow_C2_le_2_l1, bound_card_terms_times_2_l1_le_v, bound_2_3T4_C2_times_2_l1_le_v, bound_C2_v0_le_v, bound_C2_v_le_2_T, triple_T_pow_C2_le_sum_term, bound_W0_times_le_v, bound_2_3T4_C2_times_le_v, ceil_t_pow_le_T, sq_ceil_t_pow_le_z_pow_e_prime, C3_le_z_choice_cardinality_bounds_3, log2T_plus2_pow_C3_le_lam_choice_cardinality_bounds_3, C3_mul_n_plus_log2T_sq_le_kt, W3_pow2w_le_v, pow_T_half_mul_T_powC3_le_v, C3_mul_v0_le_v, z2_lam_v_le_2T, two_le_ceil_t_pow, tuple_element, h_tuple_2, h_one_le_cube, tuple_field_16⟩
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) c0_prime_bound.ge
  obtain ⟨h_cell_distance_bound_2, h_shifted_approx_struct, h_zeta_pow, h_range_base, box_extension_bound⟩ := k₃ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y
  exact ⟨{
    y := zmod_equidistribution_main.lift_to_product_zmod (1 / 2) (fun _ : σ => q₂) Y.y
    rat := matrix_word_data.predicate_monotone_upper_predicate_height_bounds (k₁ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y)
      (by have := Real.rpow_le_rpow_of_exponent_le hΘ ((le_max_left C₁ C₅).trans (le_max_left _ (max C₂ 1))); linarith) le_rfl le_rfl
    ball_bounds := (k₂ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y).trans
      (mul_le_mul_of_nonneg_right ((le_max_left C₂ 1).trans (le_max_right _ _)) (Real.sqrt_nonneg _))
    Z_satisfies_relation := ⟨h_cell_distance_bound_2, h_shifted_approx_struct, h_zeta_pow, h_range_base, box_extension_bound⟩
    abv := k₄ _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y
    upper := fun ζ hζ => matrix_word_data.le_monotone_in_delta (h5_witness _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y ζ hζ) (by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have h₁' := mul_le_mul_of_nonneg_right ((le_max_right C₁ C₅).trans (le_max_left _ (max C₂ 1))) z2_lam_v_le_2T
      have h₂' := mul_le_mul_of_nonneg_right ((le_max_right C₁ C₅).trans (le_max_left _ (max C₂ 1))) two_le_ceil_t_pow
      linarith)
    mod := h_coord_height _ (by omega) Θ B x w sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o ν e U δ δ₁ cost_structure h_cost em H Y }⟩

end spectral_character_approximation.sieve_construction_estimates
