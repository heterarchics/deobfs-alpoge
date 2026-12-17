module

public import Proofs.sieve_cone_convolution_2
public import Proofs.conjugate_generator_bound
public import Proofs.galois_conjugate
public import Proofs.weight_function_sieve_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.main_sieve_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem param_matrix (w₀ : main_construction_data_additive_combinatorics_sieve L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (extended_node_to_base : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L))
    (w : main_construction_data_additive_combinatorics_sieve L) (hw : w.tomasking_structure = w₀.tomasking_structure) {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G)
    {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (h_c0_le_one_2 : c₀ ≤ 1)
    (hP : ∀ P ∈ ω.S, max (Classical.choose (to_multilinear_map w₀ hgen hconj extended_node_to_base)) (Classical.choose (base_main_existence w₀ hgen hconj))
      ≤ (P : ℝ) ∧ r < (P : ℕ))
    (hcard : (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {β₀ : ℝ} (h_ball_bound_2 : parameter_conditions ω n k f β₀ h η) (hS : S ^ 12 ≤ h) (hG : h / c₀ ≤ G)
    {q₁ m : ℕ} [NeZero q₁] [NeZero m] (hm : Classical.choose (base_main_existence w₀ hgen hconj) ^ r * S ^ 30 ≤ m)
    (h_m_le_k4_mul3 : (4 : ℝ) ^ r * S ^ 30 ≤ m) (h_det_norm_lower_bound : valuation_and_integral_element_tools ω S n q₁)
    (h_good_regime : (Fintype.card w.D : ℝ) * Real.log (q₁ * m * m) ≤ S)
    {B₁ e₁ ν : ℝ} (hB₁ : 0 ≤ B₁) (he₁ : 0 ≤ e₁) (hν : 0 ≤ ν) (he : e₁ + 3 / S ≤ 1)
    (h_bound_ge : B₁ + S ^ 31 + Classical.choose (to_multilinear_map w₀ hgen hconj extended_node_to_base) *
        (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40 ≤ G)
    (term_evmoge : ∀ P ∈ ω.S, ∀ (s : ZMod ((P : ℕ) ^ n))
      (E : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n)),
      uniform_random_variable (fun o i => E i o) → norm_from_origin (construct_modular_element w P n (fun β i => c₀ • quaternion_lie_algebra_lift (n := k) f h η r β i) (fun _ => s) E) ≤ ν)
    (hQ : w.omega_is_good.compatibility_condition_extension_data_boundedness ω S n (fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) =>
      c₀ • quaternion_lie_algebra_lift (n := k) f h η r ν.1 ν.2.1) (fun _ => q₁ * m * m) B₁ e₁)
    (τ : L ≃ₐ[ℚ] L) :
    uniform_distribution_property w ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
        c₀ • combined_weight_element_with_hbar (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2))
      (fun _ => q₁)
      (B₁ + S ^ 31 + Classical.choose (to_multilinear_map w₀ hgen hconj extended_node_to_base) *
        (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) + S ^ 40)
      (e₁ + 3 / S) := by
  classical
  have h_height_bound_6 : 100 ≤ S := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have h_u_pos : 0 < S := by linarith
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have zero_character_bounded_denominator : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
  haveI : NeZero (q₁ * m) := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne m)⟩
  haveI : NeZero (q₁ * m * m) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne m)⟩
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
    have hc : Fintype.card w.D = Module.finrank ℚ L := by
      rw [← Module.finrank_eq_card_basis w.ω, NumberField.RingOfIntegers.rank]
    have h1 : 1 ≤ Fintype.card w.D := by
      rw [hc]
      exact Module.finrank_pos
    exact_mod_cast h1
  have l_ne_one : q₁ ≤ q₁ * m := Nat.le_mul_of_pos_right q₁ hm0
  have linear_le_tower : q₁ * m ≤ q₁ * m * m := Nat.le_mul_of_pos_right _ hm0
  have h4 : 4 * S ^ 20 ≤ S ^ 80 := by
    have h_div_le_self : (4 : ℝ) ≤ S ^ 60 := le_trans (by linarith) (le_self_pow₀ hS1 (by norm_num))
    calc 4 * S ^ 20 ≤ S ^ 60 * S ^ 20 := by gcongr
      _ = S ^ 80 := by ring
  have h_complexity_bounds : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ), q₁ ≤ q → q ≤ q₁ * m * m →
      w.parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : σ => q) := by
    intro σ _ _ q hlo hhi α
    refine ⟨?_, fun P hP' => ?_⟩
    · have pos_power_term : (0 : ℝ) < q := by exact_mod_cast lt_of_lt_of_le zero_character_bounded_denominator hlo
      have hle : Real.log q ≤ Real.log  ((q₁ : ℝ) * m * m) := Real.log_le_log pos_power_term (by exact_mod_cast hhi)
      exact le_trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)) h_good_regime
    · have h_find_spec : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
      calc 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 = ((P : ℕ)    : ℝ) ^ n * (4 * S ^ 20) := by ring
        _ ≤ ((P : ℕ) : ℝ) ^ n * S ^ 80 := mul_le_mul_of_nonneg_left h4 h_find_spec
        _ ≤ q₁ := h_det_norm_lower_bound P hP'
        _ ≤ q := by exact_mod_cast hlo
  have h_card_pow_bound : valuation_and_integral_element_tools ω S n (q₁ * m) := fun P hP' => le_trans (h_det_norm_lower_bound P hP') (by exact_mod_cast l_ne_one)
  have h_remaining_assumption : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S := by
    intro P hP'
    have hq_inv : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have h80 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have h_find_spec : ((P : ℕ) : ℝ) ^ n ≤ (q₁ : ℝ) * m * m := by
      have hb := h_det_norm_lower_bound P hP'
      have hq : (q₁ : ℝ) ≤ (q₁ : ℝ) * m * m := by exact_mod_cast le_trans l_ne_one linear_le_tower
      have commuting_prod_ne_zero : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
      nlinarith
    have nonvanishing_log_representation : (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Real.log ((q₁ : ℝ) * m * m) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h_find_spec
    have h_log_nonneg_59 : 0 ≤ Real.log ((q₁ : ℝ) * m * m) := by
      have := Real.log_natCast_nonneg (q₁ * m * m)
      push_cast at this
      exact this
    exact le_trans nonvanishing_log_representation (le_trans (le_mul_of_one_le_left h_log_nonneg_59 hD1) h_good_regime)
  have h_aeval_in_p_2 : ∀ P ∈ ω.S, r < (P : ℕ) := fun P hP' => (hP P hP').2
  have c0_pos : (0 : ℝ) < c₀ := by exact_mod_cast hc₀
  have h_c1_le_max : (c₀ : ℝ) ≤ 1 := by exact_mod_cast h_c0_le_one_2
  have norm_le_one_2 : 1 ≤ h := h_ball_bound_2.2.2.2.2.2.2.1
  have h_divisibility_2 := Classical.choose_spec (to_multilinear_map w₀ hgen hconj extended_node_to_base)
  have h_span_ideal := Classical.choose_spec (base_main_existence w₀ hgen hconj)
  have hX : 0 ≤ Classical.choose (to_multilinear_map w₀ hgen hconj extended_node_to_base) *
      (h / c₀ * (ν + 3 * (e₁ + 1 / S) + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / c₀)) := by
    have ring_hom_row_transfer_2 : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have pair_fst_arg : 1 ≤ 2 * h * S ^ 5 / c₀ := by
      rw [le_div_iff₀ c0_pos]
      nlinarith
    have hlg : 0 ≤ Real.log (2 * h * S ^ 5 / c₀) := Real.log_nonneg pair_fst_arg
    have term_gynjer : 0 ≤ h / c₀ := div_nonneg (by linarith) c0_pos.le
    exact mul_nonneg h_divisibility_2.1.le (add_nonneg (mul_nonneg term_gynjer (sq_nonneg _)) (mul_nonneg (by positivity) hlg))
  have h_s_pow_le_lam : 0 ≤ S ^ 40 := by positivity
  have s_pow_nonneg : 0 ≤ S ^ 31 := by positivity
  have h_b1_le_g : B₁ ≤ G := by linarith
  have b_le_g : B₁ + S ^ 31 ≤ G := by linarith
  have sigma_zero_result : 0 < S⁻¹ := inv_pos.mpr h_u_pos
  have h_diag_product : S⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h_height_bound_6
  have h_s_ge_ten : (0 : ℝ) ≤ S⁻¹ ^ 10 := by positivity
  have hδ1 : S⁻¹ ^ 11 ≤ S⁻¹ ^ 10 := pow_le_pow_of_le_one sigma_zero_result.le (by linarith) (by norm_num)
  have hδ2 : 3 * S⁻¹ ^ 11 + S⁻¹ ^ 11 ≤ S⁻¹ ^ 10 := by
    have : 3 * S⁻¹ ^ 11 + S⁻¹ ^ 11 = (4 * S⁻¹) * S⁻¹ ^ 10 := by ring
    rw [this]
    exact mul_le_of_le_one_left h_s_ge_ten (by linarith)
  have valuation_compat_state : 3 * S ^ 5 + 20 ≤ S ^ 6 := by
    have ring_hom_row_transfer_2 : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have : S ^ 6 = S * S ^ 5 := by ring
    rw [this]
    nlinarith
  have hiS : 0 ≤ 1 / S := by positivity
  have three_div_s : 3 / S = 3 * (1 / S) := by ring
  have h_param_size_bounds_3 : additive_combinatorics_sieve.parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D => q₁ * m * m) := by
    intro α
    obtain ⟨h1, h2⟩ := (h_complexity_bounds (σ := (Fin N × Fin k × Fin M) × Fin (r + 1) × w.D) (q₁ * m * m)
      (le_trans l_ne_one linear_le_tower) le_rfl) α
    exact ⟨le_trans (le_mul_of_one_le_left (Real.log_natCast_nonneg _) hD1) h1, h2⟩
  have h_separation_2 := h_divisibility_2.2 w hw hreg (fun P hP' => le_trans (le_max_left _ _) (hP P hP').1) f h η hc₀ h_c0_le_one_2 hcard h_aeval_in_p_2
    h_ball_bound_2 hS hG (q₂ := q₁ * m) h_card_pow_bound (h_complexity_bounds (q₁ * m) l_ne_one linear_le_tower) (one_le_pow₀ hS1) le_rfl b_le_g (by linarith)
    (by linarith) (by positivity) hδ1 hν term_evmoge
    (fun v hv1 h_projection_2 => enter hreg f h η hc₀ h_c0_le_one_2 hcard h_aeval_in_p_2 (q₂ := q₁ * m) (q₃ := q₁ * m * m) (m := m) rfl h_card_pow_bound h_m_le_k4_mul3
      (h_complexity_bounds (q₁ * m) l_ne_one linear_le_tower) h_param_size_bounds_3
      (weight_function_bounds_2.sieve_bound_divisor_coefficient w f h η h_c0_le_one_2 hcard h_ball_bound_2 h_remaining_assumption) h_b1_le_g (by linarith) hQ v ⟨hv1, h_projection_2⟩) τ
  have h_main_result_8 := h_span_ideal.2 w hw hreg (fun P hP' => le_trans (le_max_right _ _) (hP P hP').1) f h η hc₀ h_c0_le_one_2 hcard h_aeval_in_p_2
    h_ball_bound_2 (q₁ := q₁) (q₂ := q₁ * m) (m := m) rfl hm h_det_norm_lower_bound (h_complexity_bounds q₁ le_rfl (le_trans l_ne_one linear_le_tower))
    (h_complexity_bounds (q₁ * m) l_ne_one linear_le_tower) (weight_function_bounds_2.sieve_bound_automorphism_coefficient w.rational_linear_map_integrality f h η h_c0_le_one_2 hcard h_ball_bound_2 h_remaining_assumption) valuation_compat_state h_bound_ge (by positivity)
    (by linarith) hδ2 τ h_separation_2
  have h_ratio_bound_6 : e₁ + 1 / S + 1 / S + 1 / S = e₁ + 3 / S := by ring
  rw [← h_ratio_bound_6]
  exact h_main_result_8

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.main_sieve_estimates
