module

public import Proofs.component_vector_construction

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace distance_triangle_fiberwise_injectivity

theorem existence_of_threshold_constant :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    tendsto_to_zero_transverse_tendsto.x ^ a ≤ R.Z ∧
      tendsto_to_zero_transverse_tendsto.x ^ (-A) * Real.sqrt tendsto_to_zero_transverse_tendsto.N + tendsto_to_zero_transverse_tendsto.N * (R.sc'.e * R.sc'.T ^ 2) ≤
        2 * tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * Real.sqrt (tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.I) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun threshold_n _ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ⟨1, fun tendsto_to_zero_transverse_tendsto R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := hx
  have hx0 : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.x := by linarith
  have ha := R.a_nonneg
  have hA := R.bound_A_jR_ge_R
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    one_le_pow₀ (by exact_mod_cast R.q0_prime.one_lt.le)
  have hP0 : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have hypothesis_15 : tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) ≤ R.Z := by
    have := R.z_upper_bound
    nlinarith
  have one_point_weighted_sum_probabilistic_independence_bounds := R.lower_bound_z
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hypothesis_15, ?_⟩
  have hN : (tendsto_to_zero_transverse_tendsto.N : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.I := by
    have h1 : (Finset.univ : Finset (Fin tendsto_to_zero_transverse_tendsto.N)).card =
        ∑ b : Fin tendsto_to_zero_transverse_tendsto.I, (Finset.univ.filter fun ν => tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = b).card :=
      Finset.card_eq_sum_card_fiberwise (by intro _ _; exact Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    rw [h1]
    push_cast
    calc ∑ b : Fin tendsto_to_zero_transverse_tendsto.I, ((Finset.univ.filter fun ν => tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = b).card : ℝ)
        ≤ ∑ _b : Fin tendsto_to_zero_transverse_tendsto.I, tendsto_to_zero_transverse_tendsto.x := Finset.sum_le_sum fun b _ => tendsto_to_zero_transverse_tendsto.fiber_card_bound_2 b
      _ = tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.I := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hsN : Real.sqrt tendsto_to_zero_transverse_tendsto.N ≤ Real.sqrt (tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.I) := Real.sqrt_le_sqrt hN
  set s := Real.sqrt (tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.I) with hs
  set t := Real.sqrt (tendsto_to_zero_transverse_tendsto.N : ℝ) with ht
  have height_of_finite_family_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h_norm_sq_nonneg : t * t = tendsto_to_zero_transverse_tendsto.N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hxm : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) := Real.rpow_nonneg hx0.le _
  have hxA : tendsto_to_zero_transverse_tendsto.x ^ (-A) ≤ tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have t1 : tendsto_to_zero_transverse_tendsto.x ^ (-A) * t ≤ tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * s := mul_le_mul hxA hsN height_of_finite_family_nonneg hxm
  have hT' := R.sc'.sc_T_lower_bound
  have h_t_pos_2 : 0 < R.sc'.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ R.sc'.T := by linarith
  have h_case : scalar_multiple_of_set_sequence ≠ 0 := by
    rintro rfl
    rw [R.t_eq_z_pow, pow_zero] at hT'
    norm_num at hT'
  have hZT : R.Z ≤ R.sc'.T := by
    rw [R.t_eq_z_pow]
    exact le_self_pow₀ (by linarith) h_case
  have norm_sum_pos : 0 < R.Z := by linarith
  have z_sq_pos : 0 < R.Z ^ 2 := pow_pos norm_sum_pos 2
  have h_ramification_tower : R.sc'.e * R.sc'.T ^ 2 ≤ 1 / R.Z ^ 2 := by
    rw [R.e'_eq, inv_mul_eq_div, div_le_div_iff₀ (pow_pos h_t_pos_2 _) z_sq_pos]
    have h4 : R.sc'.T ^ 4 ≤ R.sc'.T ^ R.nat_matrix_to_real := pow_le_pow_right₀ analytic_approx R.nat_matrix_to_real_2
    have hZ2 : R.Z ^ 2 ≤ R.sc'.T ^ 2 := pow_le_pow_left₀ norm_sum_pos.le hZT 2
    calc R.sc'.T ^ 2 * R.Z ^ 2 ≤ R.sc'.T ^ 2 * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_left hZ2 (pow_pos h_t_pos_2 _).le
      _ = R.sc'.T ^ 4 := by ring
      _ ≤ 1 * R.sc'.T ^ R.nat_matrix_to_real := by rw [one_mul]; exact h4
  have norm_eq_a := tendsto_to_zero_transverse_tendsto.lattice_norm_exp_bound
  have x1_div_a_le_s : 1 ≤ tendsto_to_zero_transverse_tendsto.x ^ a := Real.one_le_rpow hx1 ha
  have ht_monotone_in_diameter : t ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ a := by nlinarith [sq_nonneg (t - 1)]
  have v_le_bound_expr : 2 * tendsto_to_zero_transverse_tendsto.x ^ a ≤ tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * R.Z ^ 2 := by
    have e1 : tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) = tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30) - 12) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    have h2 : tendsto_to_zero_transverse_tendsto.x ^ a ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30) - 12) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hZ2 : 100 * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) ≤ R.Z ^ 2 := by nlinarith
    calc 2 * tendsto_to_zero_transverse_tendsto.x ^ a ≤ 100 * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30) - 12) := by linarith
      _ = tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * (100 * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30))) := by rw [← e1]; ring
      _ ≤ tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * R.Z ^ 2 := mul_le_mul_of_nonneg_left    hZ2 hxm
  have t2 : (tendsto_to_zero_transverse_tendsto.N : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * s := by
    calc (tendsto_to_zero_transverse_tendsto.N : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ tendsto_to_zero_transverse_tendsto.N * (1 / R.Z ^ 2) :=
          mul_le_mul_of_nonneg_left h_ramification_tower (Nat.cast_nonneg _)
      _ = t * t / R.Z ^ 2 := by rw [h_norm_sq_nonneg]; ring
      _ ≤ s * (tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * R.Z ^ 2) / R.Z ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul hsN (ht_monotone_in_diameter.trans v_le_bound_expr) height_of_finite_family_nonneg hs0) z_sq_pos.le
      _ = tendsto_to_zero_transverse_tendsto.x ^ (-12 : ℝ) * s := by rw [mul_div_assoc, mul_div_cancel_right₀ _ z_sq_pos.ne']; ring
  linarith

end distance_triangle_fiberwise_injectivity

end spectral_character_approximation
