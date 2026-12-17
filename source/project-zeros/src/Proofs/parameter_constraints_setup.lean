module
public import Proofs.gap_condition_sieve_bound
public import Proofs.entropy_sieve_construction
public import Proofs.scaled_partition_bound
public import Proofs.iterative_construction_props

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.subexponential_matrix.construction_threshold_bounds
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.sieve_bootstrap_existence

structure base_parameter_constraints (c₂ : ℝ) (c : ℕ) (Θ : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U δ zc : ℝ) : Prop where
  hundred_le_Theta : 10 ^ 9 ≤ Θ
  m_leq_D_n : m ≤ sc.n
  shift_join : parameter_conditions η f
  f_eval_valuation_le_one : ∀ ℓ k, f ℓ k ≤ m
  linear_log_cubic_bound : ∀ s ≤ m, e s ≤ e' s
  e_zero_is_one : e' 0 = e 0
  threshold_bound_5 : Θ ^ c₂ ≤ 2 ^ G
  distance_p1X_2L : ∀ s < m, e s + G + 1 ≤ e (s + 1)
  floor : (m + 1) * Real.log 5 + c * Real.log sc.T ≤ ((e 0 : ℝ) - 1) * Real.log 2
  threshold_bound_6 : ∀ s ≤ m, (m : ℝ) ^ 2 * e' s ≤ Θ
  h_degree_bound_25 : ρ ≤ Θ
  h_energy_nonneg : 0 ≤ E
  E_le_of_singletons_le : E ≤ Θ
  epsilon_upper_bound_one_over_hundred : ε ≤ Θ ^ (-c₂)
  offset_nonneg : 0 ≤ o
  bound_20beta_times_pow : o ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2
  p_adic_torus_element_property_idempotent_eigenvalue_bounds : ∀ s ≤ m, Real.log (2 ^ e' s) ≤ sc.T ^ (1 / 2000 : ℝ)
  log_bound_29 : ∀ s ≤ m, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (2 ^ e s)
  lower_endpoint_bound : 2 * sc.n * Real.log sc.Y + c * Real.log sc.T ≤ lo
  lo_le : lo ≤ 3 * Θ
  upper_monotone_in_level : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)
  delta_nonneg_2 : 0 ≤ δ
  U_at_least_100 : 2 * sc.T ^ (1 / 2000 : ℝ) + Θ ^ 3 ≤ U
  zc_nonneg : 0 ≤ zc
  n_lq_plus_cw_le_3nY : zc ≤ lo
  theorem_sieve_with_prime_q0 : zeta_root_condition w sc h η m 0 (log_threshold_exponent η) lo (U + 30 * Real.log sc.T) zc
  env : filter_condition_structure c Θ sc h η (Fintype.card Λ * (m + 1))
  size_le_t_pow : (Fintype.card Λ * (m + 1) : ℝ) * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ)

def small_power_threshold (Θ : ℝ) : ℝ≥0 := (Θ ^ (-(10 : ℝ))).toNNReal
def ceiling_power_bound_gap_condition_sieve_construction (supported_by_K_only : ℕ) (Θ : ℝ) : ℕ := ⌈(Θ ^ 4) ^ supported_by_K_only * Θ ^ 20⌉₊
def linear_scale_factor (h Θ : ℝ) : ℝ := 2 * h * Θ ^ 10
def ratio_scale_factor (supported_by_K_only : ℕ) (h Θ : ℝ) : ℝ≥0 := (linear_scale_factor h Θ / ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ).toNNReal
def fin_succ_embedding (k : ℕ) : Fin k → ℤ := fun v => (v : ℤ) + 1
def capped_dyadic_ratio (sc : sieve_parameter_context) (G k : ℕ) : ℝ := min (2 ^ G / (2 * k)) sc.T
def sqrt_log_ratio (J : ℝ) : ℝ := Real.sqrt (10 * Real.log J / J)

structure inductive_hypothesis_bundle_gap_condition_sieve_construction (supported_by_K_only nat_matrix_to_real cS : ℕ) (c₁ Θ : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] (f : Λ → ℤ → ℕ) (e e' : ℕ → ℕ) (G : ℕ) (E ρ o ε lo U zc : ℝ) (L : List ℕ) : Prop where
  gap_condition_sieve : main_hypothesis_bundle_gap_condition_sieve_construction supported_by_K_only (Θ ^ 4) w sc h η m f (small_power_threshold Θ) (fin_succ_embedding (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ)) (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))
    (sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))) (linear_scale_factor h Θ) (ratio_scale_factor supported_by_K_only h Θ) lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3)
    (sc.T ^ 2) (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) (o + sc.T⁻¹ / 4)
    (Θ ^ (-c₁) / 4)
  h_sieve_2 : simplified_hypothesis_bundle nat_matrix_to_real w sc h η m f lo U zc ((Θ + 2) * Real.log 2 + 1) ((h * sc.T) ^ 3) (sc.T ^ 2)
    (sc.T ^ 2)⁻¹ ((e 0 : ℝ) - 1) (Θ + 2) (Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4)
  hG : 2 * (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) * capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) ≤ 2 ^ G
  lift_h_nonneg : 0 ≤ h
  h_eta_pos_4 : 0 < η
  e_zero_is_one : 1 ≤ e 0
  beta_T_bounds : ∀ α ≤ m, ((e 0 : ℝ) - 1) + 1 ≤ e α ∧ (e' α : ℝ) + 2 ≤ Θ + 2
  prime_scaled_bound : 1 / 2 + 2 * L.sum * (small_power_threshold Θ : ℝ) ≤ 1
  cast_subtraction : ((1 - 2 * L.sum * small_power_threshold Θ : ℝ≥0) : ℝ) = 1 - 2 * L.sum * (small_power_threshold Θ : ℝ)
  h_bound_124 : total_weight_bound_gap_condition_sieve_construction h η m f e E + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), weighted_entropy_sum_gap_condition_sieve_construction η m f s * ((e' s : ℝ) - e s) +
      weighted_entropy_sum_gap_condition_sieve_construction η m f m) + L.sum * error_bound_expression_gap_condition_sieve_construction supported_by_K_only sc h η (Fintype.card (Λ × Fin (m + 1))) (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) (Θ ^ 4) (linear_scale_factor h Θ)
      (Θ ^ (-c₁) / 4) (sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))) (ratio_scale_factor supported_by_K_only h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10
  gap_bound_term : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4
  gap_condition : o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (ratio_scale_factor supported_by_K_only h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹) ≤
    o + sc.T⁻¹ / 4
  gap_bound_expr : ε + L.sum * ((Θ ^ 4) ^ supported_by_K_only * (Real.sqrt (sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
    L.length * o₁ sc ≤ Θ ^ (-c₁) / 4
  gap_condition_bound : (Θ + 2) * Real.log 2 + (Real.log (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) + (70 + supported_by_K_only) * Real.log sc.T + 20 * Θ ^ 4) +
    (lo + (nat_matrix_to_real + 30) * Real.log sc.T) + (L.sum * (Real.log (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U
  nonneg_D_when_N_zero : 0 ≤ total_weight_bound_gap_condition_sieve_construction h η m f e E
  frame_K_nonneg : 0 ≤ error_bound_expression_gap_condition_sieve_construction supported_by_K_only sc h η (Fintype.card (Λ × Fin (m + 1))) (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) (Θ ^ 4) (linear_scale_factor h Θ) (Θ ^ (-c₁) / 4)
      (sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))) (ratio_scale_factor supported_by_K_only h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ∧
    0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ∧ 0 ≤ (sc.T ^ 2)⁻¹ ∧
    0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (ratio_scale_factor supported_by_K_only h Θ : ℝ) ∧ 0 ≤ 2 * (sc.T ^ 2)⁻¹ ∧
    0 ≤ (Θ ^ 4) ^ supported_by_K_only * (Real.sqrt (sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc ∧ 0 ≤ o₁ sc ∧
    0 ≤ Real.log (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) + 50 * Real.log sc.T ∧ 0 ≤ 10 * Real.log sc.T ∧
    0 ≤ Real.log (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) + (70 + supported_by_K_only) * Real.log sc.T + 20 * Θ ^ 4 ∧ 0 ≤ lo + (nat_matrix_to_real + 30) * Real.log sc.T
  midpoint_protocol : ∀ α, (wrapped_shifted_frequency_grid m f α).valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η)
  h_gap_condition_sieve : ∀ α, (scale_predicate (1 - 2 * L.sum * small_power_threshold Θ : ℝ≥0) (wrapped_shifted_frequency_grid m f) α).valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η)
  h_gap_condition : ∀ s ≤ m, zc ≤ Real.log (2 ^ e' s)
  zeta_first_n_coords : ∀ s ≤ m, Real.log (2 ^ e' s) ≤ (Θ + 2) * Real.log 2 + 1
  exponent_bound : ∀ s ≤ m, Real.log (2 ^ e' s) + 30 * Real.log sc.T ≤
    U - (L.sum * (Real.log (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))
  gap_condition_bound_2 : lo + (cS + 30) * Real.log sc.T ≤
    U - (L.sum * (Real.log (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))
  d1_upper_bound_by_hi : total_weight_bound_gap_condition_sieve_construction h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), weighted_entropy_sum_gap_condition_sieve_construction η m f s * ((e' s : ℝ) - e s) +
      L.sum * error_bound_expression_gap_condition_sieve_construction supported_by_K_only sc h η (Fintype.card (Λ × Fin (m + 1))) (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) (Θ ^ 4) (linear_scale_factor h Θ) (Θ ^ (-c₁) / 4)
        (sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))) (ratio_scale_factor supported_by_K_only h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10
  gap_condition_sieve_2 : ∀ κ : ℝ≥0, (κ : ℝ) * (1 - 2 * L.sum * small_power_threshold Θ) = 1 →
    (κ : ℝ) ≤ sc.T ^ 2 ∧ 1 ≤ (κ : ℝ) ∧ sc.e ≤ (sc.T ^ cS)⁻¹ ∧
    (κ * (total_weight_bound_gap_condition_sieve_construction h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), weighted_entropy_sum_gap_condition_sieve_construction η m f s * ((e' s : ℝ) - e s) +
      L.sum * error_bound_expression_gap_condition_sieve_construction supported_by_K_only sc h η (Fintype.card (Λ × Fin (m + 1))) (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) (Θ ^ 4) (linear_scale_factor h Θ) (Θ ^ (-c₁) / 4)
        (sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))) (ratio_scale_factor supported_by_K_only h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3))) + (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ≤
      total_weight_bound_gap_condition_sieve_construction h η m f e' (E + 1 / Θ)) ∧
    (κ * (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹) + (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)) ∧
    (κ * (o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (ratio_scale_factor supported_by_K_only h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹)) +
      (sc.T ^ 2)⁻¹ ≤ 2 * o + sc.T⁻¹) ∧
    (κ * (ε + L.sum * ((Θ ^ 4) ^ supported_by_K_only * (Real.sqrt (sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
      L.length * o₁ sc) + o₁ sc ≤ Θ ^ (-c₁)) ∧
    (U - Θ ^ 3 ≤ U - (L.sum * (Real.log (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) -
      10 * Real.log sc.T) ∧
    ∀ δ : ℝ, 0 ≤ δ → κ * (δ + L.sum * (100 * (o + sc.T⁻¹ / 4) + 5 * o₁ sc + 100 / (ratio_scale_factor supported_by_K_only h Θ : ℝ) +
      Θ ^ 4 * Real.sqrt η) + L.length * o₁ sc) + o₁ sc ≤ 2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η)

end spectral_character_approximation.subexponential_matrix.construction_threshold_bounds
