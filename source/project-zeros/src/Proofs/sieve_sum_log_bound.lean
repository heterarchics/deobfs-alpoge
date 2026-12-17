module

public import Proofs.sieve_weighted_bounds
public import Proofs.prime_log_sum_bounds_2
public import Proofs.logarithmic_inequalities

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem full_sieve_construction.sieve_sum_bound_quadratic :
    ∀ (β₀ A a : ℝ) (K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
      ∑ p ∈ R.large_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p ≤ tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ 2 := by
  intro β₀ A a K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework c B
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 2 + 2 * (|G| + 1) := ⟨_, rfl⟩
  have transition_matrix_existence : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨x₁, hx₁⟩ := exp_dominates_log_power (2 * k * (1 + k))
  refine ⟨x₁, fun tendsto_to_zero_transverse_tendsto R hx => ?_⟩
  obtain ⟨he, hK⟩ := hx₁ tendsto_to_zero_transverse_tendsto.x hx
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := lt_of_lt_of_le (Real.exp_pos 1) he
  have hx1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) he
  have l_ne_one : 1 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ tendsto_to_zero_transverse_tendsto.h := le_trans (pow_nonneg (by linarith [R.lower_bound_z]) _) R.sieve_height_bound
  have ha₀ : 0 ≤ tendsto_to_zero_transverse_tendsto.a₀ := mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions hx0.le
  have hsum : ∑ p ∈ R.large_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p =
      ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) * tendsto_to_zero_transverse_tendsto.a₀) * ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P := by
    calc ∑ p ∈ R.large_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p =
        ∑ p ∈ R.large_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * (fun n : ℕ => (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) * tendsto_to_zero_transverse_tendsto.a₀ / n) (p.1.P : ℕ) := rfl
      _ = ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
          Real.log P * (fun n : ℕ => (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) * tendsto_to_zero_transverse_tendsto.a₀ / n) P :=
            R.prime_sum_reindexing (fun n : ℕ => (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) * tendsto_to_zero_transverse_tendsto.a₀ / n)
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun P _ => by beta_reduce; ring
  have h_q0_ge_one : 1 ≤ R.q₀ ^ 2 := Nat.one_le_pow _ _ R.q0_prime.pos
  have hS := prime_log_sum_bound_spectral_character_approximation (R.q₀ ^ 2) K₀ h_q0_ge_one
  have hS0 : 0 ≤ ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P :=
    Finset.sum_nonneg fun P _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have h_mem_cast : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) ≤ k * Real.log tendsto_to_zero_transverse_tendsto.x := by
    have h_q0_norm_pos : (0 : ℝ) < R.q₀ := by exact_mod_cast R.q0_prime.pos
    have hlq : Real.log R.q₀ ≤ 1 + |G| * Real.log tendsto_to_zero_transverse_tendsto.x := by
      have hle : (R.q₀ : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ G := by rw [hG]; exact R.q_le_two_x
      calc Real.log R.q₀ ≤ Real.log (2 * tendsto_to_zero_transverse_tendsto.x ^ G) := Real.log_le_log h_q0_norm_pos hle
        _ = Real.log 2 + G * Real.log tendsto_to_zero_transverse_tendsto.x := by
            rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0]
        _ ≤ 1 + |G| * Real.log tendsto_to_zero_transverse_tendsto.x := by
            have h2 : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
            have h3 : G * Real.log tendsto_to_zero_transverse_tendsto.x ≤ |G| * Real.log tendsto_to_zero_transverse_tendsto.x :=
              mul_le_mul_of_nonneg_right (le_abs_self G) (by linarith)
            linarith
    rw [Nat.cast_pow, Real.log_pow]
    have : 0 ≤ |G| * Real.log tendsto_to_zero_transverse_tendsto.x := mul_nonneg (abs_nonneg G) (by linarith)
    rw [hk]; push_cast; nlinarith
  have log_q_zero_sq_nonneg : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have h_s_le_bound : ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P ≤
      k * (1 + k) * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 := by
    have h_ratio_ne_zero : 0 ≤ k * Real.log tendsto_to_zero_transverse_tendsto.x := mul_nonneg transition_matrix_existence (by linarith)
    calc _ ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) := hS
      _ ≤ (k * Real.log tendsto_to_zero_transverse_tendsto.x) * (1 + k * Real.log tendsto_to_zero_transverse_tendsto.x) :=
          mul_le_mul h_mem_cast (by linarith) (by linarith) h_ratio_ne_zero
      _ ≤ k * (1 + k) * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 := by
          have t : k * Real.log tendsto_to_zero_transverse_tendsto.x ≤ k * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) transition_matrix_existence
          nlinarith
  have integrality_iff_real_cast : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 := by
    have h0 : 0 ≤ tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 := by positivity
    have h1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 :=
      one_le_mul_of_one_le_of_one_le hx1 (one_le_pow₀ l_ne_one)
    have := Nat.ceil_lt_add_one h0
    unfold sieve_data_spectral_character_approximation.log_sq_ceiling
    linarith
  calc ∑ p ∈ R.large_primes_in_support, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p * tendsto_to_zero_transverse_tendsto.prime_scaled_bound p
      = ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) * tendsto_to_zero_transverse_tendsto.a₀) * ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P := hsum
    _ ≤ (2 * tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 * tendsto_to_zero_transverse_tendsto.a₀) * (k * (1 + k) * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right integrality_iff_real_cast ha₀) h_s_le_bound hS0
          (mul_nonneg (by positivity) ha₀)
    _ = tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x * (2 * k * (1 + k) * Real.log tendsto_to_zero_transverse_tendsto.x ^ 4) := by ring
    _ ≤ tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x := mul_le_mul_of_nonneg_left hK (mul_nonneg ha₀ hx0.le)
    _ = tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ 2 := by ring

theorem full_sieve_construction.sieve_log_bound :
    ∀ (C : ℝ) (β₀ A a : ℝ) (K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
      C * tendsto_to_zero_transverse_tendsto.w.supported_by_K_only * R.Z ^ 20 * Real.log (R.Z ^ 20 * (1 + average_gap R.dense_embedding R.supp +
          tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ 5 * Real.sqrt tendsto_to_zero_transverse_tendsto.I) / (tendsto_to_zero_transverse_tendsto.x * (1 + average_gap R.dense_embedding R.supp))⁻¹) ^ 2 + 10 ≤ tendsto_to_zero_transverse_tendsto.h := by
  intro C β₀ A a K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework c B
  refine ⟨6000 * |C| + 2, fun tendsto_to_zero_transverse_tendsto R hx => ?_⟩
  have hx1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x := by have := abs_nonneg C; linarith
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have h_remainder_6 : 1 ≤ 4 * (a + 30) := by linarith [R.a_nonneg]
  have integral_valued_implies_bounded_denominator : 1 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    one_le_pow₀ (by exact_mod_cast R.q0_prime.one_lt.le)
  have h_lin_indep_3 : tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) ≤ R.Z :=
    le_trans (le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) integral_valued_implies_bounded_denominator) R.z_upper_bound
  have h_is_integral_14 : tendsto_to_zero_transverse_tendsto.x ≤ R.Z := by
    calc tendsto_to_zero_transverse_tendsto.x = tendsto_to_zero_transverse_tendsto.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 h_remainder_6
      _ ≤ R.Z := h_lin_indep_3
  have h_param_14 : 6000 * |C| + 2 ≤ R.Z := le_trans hx h_is_integral_14
  have h_siegel_exists : 0 ≤ average_gap R.dense_embedding R.supp := by
    unfold average_gap
    exact Finset.sum_nonneg fun p _ =>
      mul_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) (R.dense_embedding p).approximation_bound_nonneg
  have jac_det_field : 1 ≤ R.Z := by linarith [R.lower_bound_z]
  have supported_by_k_3 : |tendsto_to_zero_transverse_tendsto.w.supported_by_K_only| ≤ R.Z := by
    rcases le_or_gt |tendsto_to_zero_transverse_tendsto.w.supported_by_K_only| 1 with h | h
    · linarith
    · calc |tendsto_to_zero_transverse_tendsto.w.supported_by_K_only| = |tendsto_to_zero_transverse_tendsto.w.supported_by_K_only| ^ 1 := (pow_one _).symm
        _ ≤ |tendsto_to_zero_transverse_tendsto.w.supported_by_K_only| ^ 10 := pow_le_pow_right₀ h.le (by norm_num)
        _ = tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ^ 10 := Even.pow_abs (by decide) _
        _ ≤ R.Z := R.bound_le_S
  have hh : R.Z ^ (10 * cubic_degree_bound_bounded_height_framework + 100) ≤ tendsto_to_zero_transverse_tendsto.h :=
    le_trans (pow_le_pow_right₀ jac_det_field (by omega)) R.sieve_height_bound
  have hI1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I := by exact_mod_cast R.I_pos
  have h_sym_in_implies : Real.sqrt tendsto_to_zero_transverse_tendsto.I ≤ tendsto_to_zero_transverse_tendsto.I := by
    calc Real.sqrt tendsto_to_zero_transverse_tendsto.I ≤ Real.sqrt ((tendsto_to_zero_transverse_tendsto.I : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = tendsto_to_zero_transverse_tendsto.I := Real.sqrt_sq (by linarith)
  have boolean_component_weight : tendsto_to_zero_transverse_tendsto.x ^ 6 * Real.sqrt tendsto_to_zero_transverse_tendsto.I ≤ R.Z := by
    calc tendsto_to_zero_transverse_tendsto.x ^ 6 * Real.sqrt tendsto_to_zero_transverse_tendsto.I ≤ tendsto_to_zero_transverse_tendsto.x ^ 6 * tendsto_to_zero_transverse_tendsto.x ^ a :=
          mul_le_mul_of_nonneg_left (le_trans h_sym_in_implies tendsto_to_zero_transverse_tendsto.principal_ideal_in_integral_closure) (by positivity)
      _ = tendsto_to_zero_transverse_tendsto.x ^ ((6 : ℝ) + a) := by
          rw [Real.rpow_add hx0, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.a_nonneg])
      _ ≤ R.Z := h_lin_indep_3
  exact composite_log_bound C R.Z tendsto_to_zero_transverse_tendsto.h (average_gap R.dense_embedding R.supp) tendsto_to_zero_transverse_tendsto.x (Real.sqrt tendsto_to_zero_transverse_tendsto.I) tendsto_to_zero_transverse_tendsto.w.supported_by_K_only cubic_degree_bound_bounded_height_framework R.lower_bound_z h_param_14 hx1 h_is_integral_14
    h_siegel_exists R.combined_norm_upper_bound supported_by_k_3 hh (Real.sqrt_nonneg _) boolean_component_weight

end spectral_character_approximation
