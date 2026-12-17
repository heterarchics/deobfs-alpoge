module
public import Proofs.sieve_complexity_bounds
public import Proofs.weight_threshold_estimate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace spectral_character_approximation.subexponential_matrix.construction_threshold_bounds.kappa_parameter_inequality_bounds

theorem kappa_bounds_from_product_eq_one {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (main_implication_one_holds_number_theoretic_transfer : a ≤ 1 / 2) (h : κ * (1 - a) = 1) :
    1 ≤ κ ∧ κ ≤ 2 ∧ κ - 1 ≤ 2 * a := by
  have h1 : 1 ≤ κ := by nlinarith [mul_nonneg hκ ha]
  have h2 : κ ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left main_implication_one_holds_number_theoretic_transfer hκ]
  exact ⟨h1, h2, by nlinarith [mul_le_mul_of_nonneg_right h2 ha]⟩

theorem kappa_times_x_le_two_B {κ X B : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hX : X ≤ B) (hB : 0 ≤ B) : κ * X ≤ 2 * B := by
  nlinarith [mul_le_mul_of_nonneg_left hX h0, mul_le_mul_of_nonneg_right h2 hB]

theorem kappa_linear_combination_bound {κ D₀ W D' Q₁ len P y Θ : ℝ} (h1 : 1 ≤ κ) (hκ : κ - 1 ≤ 8 * (Θ ^ 9)⁻¹)
    (hΘ : 10 ≤ Θ) (heq : D₀ + W = D') (hD' : D' ≤ 2 * y * Θ ^ 2) (hy : 0 ≤ y)
    (hQ₁ : 0 ≤ Q₁) (h_last_bound_3 : 0 ≤ len) (hP : 0 ≤ P) (hsum' : Q₁ + (len + 2) * P ≤ y / (100 * Θ)) :
    κ * (D₀ + W + Q₁ + len * P) + P ≤ D' + y / Θ := by
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have hQ : 0 ≤ Q₁ + len * P := add_nonneg hQ₁ (mul_nonneg h_last_bound_3 hP)
  have hsum : Q₁ + len * P + P ≤ y / (100 * Θ) := by linarith
  clear hsum'
  generalize len * P = Q₂ at hQ hsum ⊢
  have norm_nonneg_z : 0 ≤ y / Θ := div_nonneg hy h_cast_nonneg_4.le
  have h_t_eq : y / (100 * Θ) = y / Θ / 100 := by rw [div_div, mul_comm]
  rw [h_t_eq] at hsum
  have h_witness_11 : y / Θ ≤ y * Θ ^ 2 := by
    rw [div_le_iff₀ h_cast_nonneg_4]
    have h3 : 1 ≤ Θ ^ 2 * Θ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hy]
  have hX : D₀ + W + Q₁ + Q₂ = D' + (Q₁ + Q₂) := by rw [← heq]; ring
  rw [hX]
  have hB : D' + (Q₁ + Q₂) ≤ 3 * y * Θ ^ 2 := by nlinarith
  have transition_matrix_existence : 0 ≤ κ - 1 := by linarith
  have hs : (κ - 1) * (D' + (Q₁ + Q₂)) ≤ 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) :=
    (mul_le_mul_of_nonneg_left hB transition_matrix_existence).trans (mul_le_mul_of_nonneg_right hκ (by positivity))
  have h_four_le_b_pow : 48 * Θ ≤ Θ ^ 7 := by
    calc 48 * Θ ≤ 10 ^ 6 * Θ := by nlinarith
      _ ≤ Θ ^ 6 * Θ := by gcongr
      _ = Θ ^ 7 := by ring
  have aeval_homogeneous_scaling_span_integrality_transcendence : 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) ≤ y / Θ / 2 := by
    have norm_inv_two_complex_le_one : (Θ ^ 2)⁻¹ * Θ ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
    have e : 8 * (Θ ^ 9)⁻¹ * (3 * y * Θ ^ 2) = 24 * y * (Θ ^ 7)⁻¹ := by
      rw [show Θ ^ 9 = Θ ^ 7 * Θ ^ 2 by ring, mul_inv]
      linear_combination (24 * y * (Θ ^ 7)⁻¹) * norm_inv_two_complex_le_one
    have hi : (Θ ^ 7)⁻¹ ≤ (48 * Θ)⁻¹ := inv_anti₀ (by positivity) h_four_le_b_pow
    rw [e, show y / Θ / 2 = 24 * y * (48 * Θ)⁻¹ by rw [mul_inv]; ring]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  nlinarith

theorem kappa_cubic_bound {κ ρ sM A N len s2 Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1000 ≤ Θ) (b_mem_m : 1 ≤ sM)
    (hρ : ρ ≤ Θ) (h_poly_coeff_nonneg : 0 ≤ A) (hA : A ≤ 12 / 1000 * Θ ^ 2 * sM) (hN : N ≤ 2 * Θ)
    (hl : len ≤ 2 * Θ) (hs0 : 0 ≤ s2) (hs1 : s2 ≤ 1) :
    κ * (ρ * sM + N * A + len * s2) + s2 ≤ Θ ^ 3 * sM := by
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have h_sqrt_nonneg_10 : 0 ≤ sM := by linarith
  have a1 : ρ * sM ≤ Θ * sM := mul_le_mul_of_nonneg_right hρ h_sqrt_nonneg_10
  have a2 : N * A ≤ 2 * Θ * (12 / 1000 * Θ ^ 2 * sM) := mul_le_mul hN hA h_poly_coeff_nonneg (by linarith)
  have a3 : len * s2 ≤ 2 * Θ * 1 := mul_le_mul hl hs1 hs0 (by linarith)
  have hB0 : 0 ≤ Θ * sM + 2 * Θ * (12 / 1000 * Θ ^ 2 * sM) + 2 * Θ * 1 := by positivity
  have hκ := kappa_times_x_le_two_B h0 h2 (show ρ * sM + N * A + len * s2 ≤ _ by linarith) hB0
  have choice_2_aI1_n1_le_k0_2T : 1000 * (Θ * sM) ≤ Θ ^ 3 * sM := by
    have e : Θ ^ 3 * sM = Θ ^ 2 * (Θ * sM) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg h_cast_nonneg_4 h_sqrt_nonneg_10)
  have choice_a_n1_bound : Θ ≤ Θ * sM := le_mul_of_one_le_right h_cast_nonneg_4 b_mem_m
  nlinarith

theorem kappa_bound_with_s1 {κ o N len pm_identity s1 r Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1 ≤ Θ) (ho : 0 ≤ o)
    (valuation_bound_submodule_2 : 0 ≤ N) (hN : N ≤ 2 * Θ) (h_last_bound_3 : 0 ≤ len) (hl : len ≤ 2 * Θ) (zero_character_bounded_denominator : 0 ≤ pm_identity)
    (hq : 1000 * Θ * pm_identity ≤ s1) (hr0 : 0 ≤ r) (hr : r ≤ 30 * pm_identity) :
    κ * (o + N * (100 * pm_identity + r) + len * (2 * pm_identity)) + pm_identity ≤ 2 * o + s1 := by
  have a1 : N * (100 * pm_identity + r) ≤ 2 * Θ * (130 * pm_identity) :=
    mul_le_mul hN (by linarith) (by linarith) (by linarith)
  have a2 : len * (2 * pm_identity) ≤ 2 * Θ * (2 * pm_identity) := mul_le_mul_of_nonneg_right hl (by linarith)
  have a3 : 0 ≤ N * (100 * pm_identity + r) := mul_nonneg valuation_bound_submodule_2 (by linarith)
  have a_le_t_minus_invR_times_J_with_Q : 0 ≤ len * (2 * pm_identity) := mul_nonneg h_last_bound_3 (by linarith)
  have hB := kappa_times_x_le_two_B h0 h2 (le_refl (o + N * (100 * pm_identity + r) + len * (2 * pm_identity))) (by linarith)
  have ackermann_bound_by_A : 1 * pm_identity ≤ Θ * pm_identity := mul_le_mul_of_nonneg_right hΘ zero_character_bounded_denominator
  nlinarith

theorem kappa_small_error_bound {κ ε Z₁ Z₂ o₁ q : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hq : 0 ≤ q) (hε : ε ≤ q / 100)
    (one_point_weighted_sum_probabilistic_independence_bounds : Z₁ + Z₂ ≤ q / 100) (ho : o₁ ≤ q / 100) : κ * (ε + Z₁ + Z₂) + o₁ ≤ q := by
  have := kappa_times_x_le_two_B h0 h2 (show ε + Z₁ + Z₂ ≤ q / 50 by linarith) (by linarith)
  linarith

theorem lower_bound_subtraction {U N len valuation_extension_property_via_adjoin ℓ Θ : ℝ} (hΘ : 1000 ≤ Θ) (valuation_bound_submodule_2 : 0 ≤ N) (hN : N ≤ 2 * Θ)
    (hl : len ≤ 2 * Θ) (nonneg_l : 0 ≤ ℓ) (hℓ : 1000000 * ℓ ≤ 3 * Θ) (hk : valuation_extension_property_via_adjoin ≤ ℓ) :
    U - Θ ^ 3 ≤ U - (N * (valuation_extension_property_via_adjoin + 50 * ℓ) + len * (10 * ℓ)) - 10 * ℓ := by
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have a1 : N * (valuation_extension_property_via_adjoin + 50 * ℓ) ≤ N * (51 * ℓ) := mul_le_mul_of_nonneg_left (by linarith) valuation_bound_submodule_2
  have a2 : N * (51 * ℓ) ≤ 2 * Θ * (51 * ℓ) := mul_le_mul_of_nonneg_right hN (by linarith)
  have a3 : len * (10 * ℓ) ≤ 2 * Θ * (10 * ℓ) := mul_le_mul_of_nonneg_right hl (by linarith)
  have a_le_t_minus_invR_times_J_with_Q : Θ * (1000000 * ℓ) ≤ Θ * (3 * Θ) := mul_le_mul_of_nonneg_left hℓ h_cast_nonneg_4
  have ackermann_bound_by_A : Θ * Θ * 1000 ≤ Θ * Θ * Θ := mul_le_mul_of_nonneg_left hΘ (mul_nonneg h_cast_nonneg_4 h_cast_nonneg_4)
  have iterate_ack_four_le_ack_six : Θ * 1 ≤ Θ * Θ := mul_le_mul_of_nonneg_left (by linarith) h_cast_nonneg_4
  nlinarith

theorem kappa_high_degree_bound {κ δ N len o s1 o₁ r h_ennreal_bound Θ : ℝ} (h0 : 0 ≤ κ) (h2 : κ ≤ 2) (hΘ : 1000 ≤ Θ)
    (hδ : 0 ≤ δ) (ho : 0 ≤ o) (valuation_bound_submodule_2 : 0 ≤ N) (hN : N ≤ 2 * Θ) (h_last_bound_3 : 0 ≤ len) (hl : len ≤ 2 * Θ)
    (hs0 : 0 ≤ s1) (hs : s1 ≤ o₁) (hr0 : 0 ≤ r) (hr : r ≤ 100 * o₁) (hη : 0 ≤ h_ennreal_bound) :
    κ * (δ + N * (100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * h_ennreal_bound) + len * o₁) + o₁ ≤
      2 * δ + Θ ^ 6 * (o + o₁ + h_ennreal_bound) := by
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have ho₁ : 0 ≤ o₁ := le_trans hs0 hs
  have hI0 : 0 ≤ 100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * h_ennreal_bound := by positivity
  have hI : 100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * h_ennreal_bound ≤ 100 * o + 130 * o₁ + Θ ^ 4 * h_ennreal_bound := by
    linarith
  have a1 := mul_le_mul hN hI hI0 (by linarith : (0 : ℝ) ≤ 2 * Θ)
  have a2 : len * o₁ ≤ 2 * Θ * o₁ := mul_le_mul_of_nonneg_right hl ho₁
  have a3 := mul_nonneg valuation_bound_submodule_2 hI0
  have a_le_t_minus_invR_times_J_with_Q : 0 ≤ len * o₁ := mul_nonneg h_last_bound_3 ho₁
  have hB := kappa_times_x_le_two_B h0 h2
    (le_refl (δ + N * (100 * (o + s1 / 4) + 5 * o₁ + r + Θ ^ 4 * h_ennreal_bound) + len * o₁)) (by linarith)
  have pair_five_eq_inv : (1000 : ℝ) ≤ Θ ^ 5 := by
    calc (1000 : ℝ) ≤ Θ := hΘ
      _ = Θ * 1 ^ 4 := by ring
      _ ≤ Θ * Θ ^ 4 := by gcongr
      _ = Θ ^ 5 := by ring
  have ceiling_quotient_formula : 1000 * Θ ≤ Θ ^ 6 := by
    calc 1000 * Θ ≤ Θ ^ 5 * Θ := mul_le_mul_of_nonneg_right pair_five_eq_inv h_cast_nonneg_4
      _ = Θ ^ 6 := by ring
  have degree_formula_local_embedding_approximation : 4 * Θ ^ 5 ≤ Θ ^ 6 := by
    calc 4 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Θ ^ 6 := by ring
  nlinarith [mul_le_mul_of_nonneg_right ceiling_quotient_formula ho, mul_le_mul_of_nonneg_right ceiling_quotient_formula ho₁,
    mul_le_mul_of_nonneg_right degree_formula_local_embedding_approximation hη, mul_le_mul_of_nonneg_right h_defect_lower_bound ho₁]

theorem sqrt_bound_by_theta {Θ : ℝ} (hΘ : 10 ≤ Θ) : Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Θ := by
  have linear_le_tower : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h1 := mul_le_mul_of_nonneg_left linear_le_tower.le (by linarith : (0 : ℝ) ≤ Θ + 2)
  calc Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Real.sqrt (Θ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = Θ := Real.sqrt_sq (by linarith)

theorem bounded_product_inequality_kappa_parameter_inequality_bounds {s z ℓ Θ : ℝ} (hs : 0 ≤ s) (hz : z ≤ Θ) (hΘ : 0 ≤ Θ) (nonneg_l : 0 ≤ ℓ)
    (hℓ : 1000000 * ℓ ≤ 3 * Θ) : 2000 * (s * z) * (2 * ℓ) ≤ 12 / 1000 * Θ ^ 2 * s := by
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hs) nonneg_l
  have h2 := mul_le_mul_of_nonneg_left hℓ (mul_nonneg hs hΘ)
  nlinarith [h1, h2]

end spectral_character_approximation.subexponential_matrix.construction_threshold_bounds.kappa_parameter_inequality_bounds

namespace spectral_character_approximation.subexponential_matrix.construction_threshold_bounds
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.sieve_bootstrap_existence spectral_character_approximation.subexponential_matrix

set_option maxHeartbeats 800000 in
theorem main_complexity_bound_sieve_complexity_parameter_bounds_3 (supported_by_K_only nat_matrix_to_real cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * supported_by_K_only + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (supported_by_K_only + nat_matrix_to_real + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : base_parameter_constraints (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : parameter_constraints_sieve_complexity_parameter_bounds supported_by_K_only c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (∀ κ : ℝ≥0, (κ : ℝ) * (1 - 2 * L.sum * small_power_threshold Θ) = 1 →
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
      Θ ^ 4 * Real.sqrt η) + L.length * o₁ sc) + o₁ sc ≤ 2 * δ + Θ ^ 6 * (o + o₁ sc + Real.sqrt η)) := by
  intro κ hκ
  have hc' : 1000000 * (supported_by_K_only + nat_matrix_to_real + cS + ⌈c₁⌉₊ + 1) ≤ c := by norm_num at hc; omega
  have hce : 10 ^ 6 * (supported_by_K_only + ⌈c₁⌉₊ + 1) ≤ c := le_trans (Nat.mul_le_mul_left _ (by omega)) hc
  obtain ⟨hK0, h_complexity_bound_3, h_sieve_bound_5, h_complexity_bound_10⟩ := main_inequality_abstract_sieve_complexity_parameter_bounds supported_by_K_only c₁ hc₁ c hce F
  have h_w_c6_norm_bound : 1000000 ≤ c := by omega
  have h_c6_eq : (1000000 : ℝ) ≤ c := by exact_mod_cast h_w_c6_norm_bound
  have hΘ : (10 : ℝ) ^ 9 ≤ Θ := F.hundred_le_Theta
  have theta_power_bound_2 : (1000 : ℝ) ≤ Θ := by linarith
  have h_theta_ge_ten : (10 : ℝ) ≤ Θ := by linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := by linarith
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_log_nonneg_30 : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have hℓ : 1000000 * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right h_c6_eq h_log_nonneg_30) F.log_bound_4
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ L.sum := Nat.cast_nonneg _
  have h_lattice_norm_bound : (L.sum : ℝ) ≤ 2 * Θ := F.lattice_norm_exp_bound
  have h_last_bound_3 : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
  have hl : (L.length : ℝ) ≤ 2 * Θ := le_trans F.support_exponent_le_of_norm_le_pow F.lattice_norm_exp_bound
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx : (1 : ℝ) ≤ sc.T ^ 3).trans (F.T_pow 3 (by omega))
  have hh : (0 : ℝ) ≤ h := by linarith
  have h_scaled_bound_le_threshold : 1000 * Θ ≤ sc.T := by
    calc 1000 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right theta_power_bound_2 h_cast_nonneg_4.le
      _ = Θ ^ 2 := by ring
      _ ≤ sc.T := F.theta_power_le_threshold 2 (by omega)
  have h_indep_family_2 : sc.T ≤ sc.T ^ 2 := by
    calc sc.T = sc.T * 1 := by ring
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_left analytic_approx valuation_subring_integral.le
      _ = sc.T ^ 2 := by ring
  have htT : sc.T ^ 2 ≤ (ratio_scale_factor supported_by_K_only h Θ : ℝ) := by
    refine le_trans ?_ F.t_lower_bound
    rw [le_div_iff₀ (by positivity)]
    calc sc.T ^ 2 * Θ ^ (4 * supported_by_K_only + 10) ≤ sc.T ^ 2 * sc.T :=
          mul_le_mul_of_nonneg_left (F.theta_power_le_threshold _ (by omega)) (by positivity)
      _ = sc.T ^ 3 := by ring
      _ ≤ h := F.T_pow 3 (by omega)
  have iterated_tower_bounds_2 : (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ valuation_subring_integral h_indep_family_2
  have h_theta_error_bound : sc.T⁻¹ ≤ o₁ sc := by
    show sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5))
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hθ : ((small_power_threshold Θ : ℝ≥0) : ℝ) = (Θ ^ 10)⁻¹ := by
    have eval_sum_result : Θ ^ (10 : ℝ) = Θ ^ (10 : ℕ) := by exact_mod_cast Real.rpow_natCast Θ 10
    unfold small_power_threshold
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg h_cast_nonneg_4.le _), Real.rpow_neg h_cast_nonneg_4.le, eval_sum_result]
  have bilinear_vanishing_main_implication : Θ * (Θ ^ 10)⁻¹ = (Θ ^ 9)⁻¹ := by
    rw [show Θ ^ 10 = Θ * Θ ^ 9 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ h_cast_nonneg_4.ne', one_mul]
  have ha0 : 0 ≤ 2 * (L.sum : ℝ) * (small_power_threshold Θ : ℝ) := by positivity
  have ha : 2 * (L.sum : ℝ) * (small_power_threshold Θ : ℝ) ≤ 4 * (Θ ^ 9)⁻¹ := by
    rw [hθ]
    calc 2 * (L.sum : ℝ) * (Θ ^ 10)⁻¹ ≤ 2 * (2 * Θ) * (Θ ^ 10)⁻¹ := by gcongr
      _ = 4 * (Θ * (Θ ^ 10)⁻¹) := by ring
      _ = 4 * (Θ ^ 9)⁻¹ := by rw [bilinear_vanishing_main_implication]
  have h_sub_ne_zero : (Θ ^ 9)⁻¹ ≤ 1 / 100 := by
    have lam_ge_hundred : (100 : ℝ) ≤ Θ ^ 9 := by
      calc (100 : ℝ) ≤ 10 ^ 9 := by norm_num
        _ ≤ Θ ^ 9 := by gcongr
    rw [one_div]; exact inv_anti₀ (by norm_num) lam_ge_hundred
  obtain ⟨from_membership, transfer_prop_a, k_at_least_three⟩ := kappa_parameter_inequality_bounds.kappa_bounds_from_product_eq_one (NNReal.coe_nonneg κ) ha0 (by linarith) hκ
  have truncated_lemma : (κ : ℝ) - 1 ≤ 8 * (Θ ^ 9)⁻¹ := by linarith
  have h_nonneg_expression : (0 : ℝ) ≤ κ := NNReal.coe_nonneg κ
  refine ⟨le_trans transfer_prop_a (by linarith), from_membership, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact H.env.linear_log_cubic_bound.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega)))
  ·
    have eta_le_one : η ≤ 1 / 100 := by
      refine F.eta_bound_7.trans ?_
      calc Θ ^ (-(c : ℝ)) ≤ Θ ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (by linarith)
        _ = Θ⁻¹ := Real.rpow_neg_one Θ
        _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    have h_m_le_theta : (m : ℝ) ≤ Θ := by
      have h_witness_27 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      calc (m : ℝ) = m * 1 := by ring
        _ ≤ m * m := mul_le_mul_of_nonneg_left h_witness_27 (Nat.cast_nonneg m)
        _ = (m : ℝ) ^ 2 := by ring
        _ ≤ Θ := F.polynomial_inequality_bound_bounded_growth_height_transcendence
    have interpolation_eq_sum := main_estimate_and_bounds hh F.h_eta_pos_4 eta_le_one H.shift_join H.f_eval_valuation_le_one H.linear_log_cubic_bound F.threshold_bound_6 H.h_energy_nonneg H.E_le_of_singletons_le h_defect_lower_bound h_m_le_theta
    have h_mem_t : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
    have hP0 : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) :=
      mul_nonneg (by positivity) (Real.log_nonneg (one_le_pow₀ h_mem_t))
    have h_k_exists_2 : total_weight_bound_gap_condition_sieve_construction h η m f e' (E + 1 / Θ) =
        total_weight_bound_gap_condition_sieve_construction h η m f e' E + h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / Θ := by
      unfold total_weight_bound_gap_condition_sieve_construction; ring
    rw [h_k_exists_2]
    exact kappa_parameter_inequality_bounds.kappa_linear_combination_bound from_membership truncated_lemma h_theta_ge_ten interpolation_eq_sum.1 (interpolation_eq_sum.2.2.1.trans_eq (by ring)) (by positivity)
      (mul_nonneg valuation_bound_submodule_2 hK0) h_last_bound_3 hP0 h_complexity_bound_3
  ·
    have omega1_relation : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
    have b_mem_m : 1 ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith [F.m_lower_bound_3])
    have hA : 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
        Real.log (sc.T ^ 2) ≤ 12 / 1000 * Θ ^ 2 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
      rw [Real.sqrt_mul omega1_relation, Real.log_pow]
      push_cast
      exact kappa_parameter_inequality_bounds.bounded_product_inequality_kappa_parameter_inequality_bounds (Real.sqrt_nonneg _) (kappa_parameter_inequality_bounds.sqrt_bound_by_theta h_theta_ge_ten) h_cast_nonneg_4.le
        h_log_nonneg_30 hℓ
    have h_poly_coeff_nonneg : 0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
        Real.log (sc.T ^ 2) := mul_nonneg (by positivity) (Real.log_nonneg (one_le_pow₀ analytic_approx))
    have hs1 : (sc.T ^ 2)⁻¹ ≤ 1 := by
      simpa using inv_anti₀ one_pos (one_le_pow₀ analytic_approx : (1 : ℝ) ≤ sc.T ^ 2)
    exact kappa_parameter_inequality_bounds.kappa_cubic_bound h_nonneg_expression transfer_prop_a theta_power_bound_2 b_mem_m H.h_degree_bound_25 h_poly_coeff_nonneg hA h_lattice_norm_bound hl (by positivity) hs1
  ·
    have hq : 1000 * Θ * (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := by
      rw [show (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ by rw [sq, mul_inv]]
      calc 1000 * Θ * (sc.T⁻¹ * sc.T⁻¹) ≤ sc.T * (sc.T⁻¹ * sc.T⁻¹) :=
            mul_le_mul_of_nonneg_right h_scaled_bound_le_threshold (by positivity)
        _ = sc.T⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ valuation_subring_integral.ne', one_mul]
    have hr : 30 / (ratio_scale_factor supported_by_K_only h Θ : ℝ) ≤ 30 * (sc.T ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) htT) (by norm_num)
    exact kappa_parameter_inequality_bounds.kappa_bound_with_s1 h_nonneg_expression transfer_prop_a h_defect_lower_bound H.offset_nonneg valuation_bound_submodule_2 h_lattice_norm_bound h_last_bound_3 hl (by positivity) hq
      (by positivity) hr
  ·
    have hε : ε ≤ Θ ^ (-c₁) / 100 := by
      refine le_trans H.epsilon_upper_bound_one_over_hundred ?_
      have hcc : c₁ + 1 ≤ (c : ℝ) := by
        have h1 : ((⌈c₁⌉₊ + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast (by omega : ⌈c₁⌉₊ + 1 ≤ c)
        push_cast at h1
        linarith [Nat.le_ceil c₁]
      calc Θ ^ (-(c : ℝ)) ≤ Θ ^ (-c₁ + -1) := Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (by linarith)
        _ = Θ ^ (-c₁) * Θ⁻¹ := by rw [Real.rpow_add h_cast_nonneg_4, Real.rpow_neg_one]
        _ ≤ Θ ^ (-c₁) / 100 := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith))
            (Real.rpow_nonneg h_cast_nonneg_4.le _)
    exact kappa_parameter_inequality_bounds.kappa_small_error_bound h_nonneg_expression transfer_prop_a (Real.rpow_nonneg h_cast_nonneg_4.le _) hε h_sieve_bound_5 h_complexity_bound_10
  ·
    have transition_matrix_existence : (0 : ℝ) < ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ := lt_of_lt_of_le (by positivity) F.cur_k_pow_60_le_T
    have h_length_bound_2 : (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) ≤ sc.T := by
      refine le_trans F.tail_span_le_full_span ?_
      calc 2 * ((Θ ^ 4) ^ supported_by_K_only * Θ ^ 20) ≤ Θ * Θ ^ (4 * supported_by_K_only + 20) := by
            rw [← pow_mul, ← pow_add]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ (4 * supported_by_K_only + 21) := by ring
        _ ≤ sc.T := F.theta_power_le_threshold _ (by omega)
    exact kappa_parameter_inequality_bounds.lower_bound_subtraction theta_power_bound_2 valuation_bound_submodule_2 h_lattice_norm_bound hl h_log_nonneg_30 hℓ (Real.log_le_log transition_matrix_existence h_length_bound_2)
  ·
    intro δ' h_delta_prime_bound
    have lam_ge_hundred : 100 / (ratio_scale_factor supported_by_K_only h Θ : ℝ) ≤ 100 * o₁ sc := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((inv_anti₀ (by positivity) htT).trans (iterated_tower_bounds_2.trans h_theta_error_bound))
        (by norm_num)
    exact kappa_parameter_inequality_bounds.kappa_high_degree_bound h_nonneg_expression transfer_prop_a theta_power_bound_2 h_delta_prime_bound H.offset_nonneg valuation_bound_submodule_2 h_lattice_norm_bound h_last_bound_3 hl
      (inv_nonneg.mpr valuation_subring_integral.le) h_theta_error_bound (by positivity) lam_ge_hundred (Real.sqrt_nonneg η)

end spectral_character_approximation.subexponential_matrix.construction_threshold_bounds
