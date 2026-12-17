module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.complexity_bound_proof
public import Proofs.approximation_existence_3
public import Proofs.power_approximation_estimate

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

theorem main_existence_theorem_sieve_construction_estimates_3 (hH : uniform_nonempty_property) (hT : spectral_character_approximation.pairing_pattern_structure.main_complexity_bound_statement) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C : ℝ, 1 ≤ C ∧
    ∀ A : ℝ, ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (sign_order_encard_bounds : ℕ) (D R o ε U δ : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → threshold_conditions c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → exponential_growth_condition η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ sign_order_encard_bounds →
    (sign_order_encard_bounds : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ S : approximation_data_structure_sieve_construction_estimates w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      (∃ ζ : ∀ α : σ₀ × Fin (r + 1), structure_with_cell_distance_bound w sc q' ((piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2).iterative_join h η),
        (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) ∧
        corner_distance_structure (lift_and_scale_box_element r S.st.y q' (Real.toNNReal (2 / 5 * h)) sign_order_encard_bounds) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)
          ((C * ε + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))))) ∧
      zmod_equidistribution_main.lwe_rounding_error_bound sc (fun α : σ₀ × Fin (r + 1) => (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2).iterative_join h η)
        (lift_and_scale_box_element r S.st.y q' (Real.toNNReal (2 / 5 * h)) sign_order_encard_bounds) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
        (C * δ + C * r ^ 2 * o + Θ ^ (-A)) := by
  obtain ⟨h_existence_2, hN⟩ := approximation_existence_and_power_bounds.main_approximation_existence_approximation_existence_and_power_bounds hH hT
  obtain ⟨h_submodule_result, hA⟩ := approximation_existence_and_power_bounds.main_complex_estimate hH hT
  refine ⟨max h_existence_2 h_submodule_result, fun ce hce => ?_⟩
  obtain ⟨galois_descent_framework, hN⟩ := hN ce (le_of_max_le_left hce)
  obtain ⟨CA, hA⟩ := hA ce (le_of_max_le_right hce)
  refine ⟨max (max galois_descent_framework CA) 1, le_max_right _ _, fun A => ?_⟩
  obtain ⟨cN, hN⟩ := hN (max (max galois_descent_framework CA) 1) ((le_max_left galois_descent_framework CA).trans (le_max_left _ _)) A
  obtain ⟨combined_param, hA⟩ := hA (max (max galois_descent_framework CA) 1) ((le_max_right galois_descent_framework CA).trans (le_max_left _ _)) A
  refine ⟨max cN combined_param, ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ sign_order_encard_bounds D R o ε U δ h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result hd_one_one h12 h13 one_minus_s_sq h_pow_le_6 pow_k_eq_16 apply_bound_lemma one_le_pow_eighteen u_pow_pos h_pow_le_pow_48 h21 blocks_eq h23 h_sq_le_pow4 S
  exact ⟨hN (max cN combined_param) (le_max_left _ _) Θ B x w sc h η m r σ₀ g q q' sign_order_encard_bounds D R o ε U δ h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result hd_one_one h12 h13 one_minus_s_sq h_pow_le_6 pow_k_eq_16 apply_bound_lemma one_le_pow_eighteen u_pow_pos h_pow_le_pow_48 h21 blocks_eq h23 h_sq_le_pow4 S,
    hA (max cN combined_param) (le_max_right _ _) Θ B x w sc h η m r σ₀ g q q' sign_order_encard_bounds D R o ε U δ h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result hd_one_one h12 h13 one_minus_s_sq h_pow_le_6 pow_k_eq_16 apply_bound_lemma one_le_pow_eighteen u_pow_pos h_pow_le_pow_48 h21 blocks_eq h23 h_sq_le_pow4 S⟩

end spectral_character_approximation.sieve_construction_estimates
