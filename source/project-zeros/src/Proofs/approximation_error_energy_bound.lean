module

public import Proofs.truncation_coefficient_reduction

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.main_energy_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximation_error_bound_main_energy_and_height_bounds (E : main_structure_spectral_character_approximation L) {r q : ℕ} (σ : ℕ → ℝ) (X : product_finite_type → vec_mod_q E.w.D q)
    (V : product_finite_type → vec_mod_q E.w.D (E.P ^ r)) (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hA : ∀ j, σ j ≤ E.A)
    {δ : ℝ} (h_delta_nonneg_3 : 0 ≤ δ) (hδ : ∀ j < r, dist (kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) X)) (kernel_quotient_path_construction E.w.W (reduce_mod_prime_power E (j + 1) V)) ≤ δ) :
    dist (E.weighted_sum_motive σ r X) (weighted_divisor_sum E σ V) ≤ E.A * δ := by
  unfold main_structure_spectral_character_approximation.weighted_sum_motive weighted_divisor_sum
  refine (dist_weighted_avg_le_sum_dist _ _ _).trans ?_
  have hΔ : ∀ a, (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) = σ a - σ (a + 1) :=
    fun a => Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ a)))
  calc ∑ j ∈ Finset.range r, dist ((σ j - σ (j + 1)).toNNReal • kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) X))
          ((σ j - σ (j + 1)).toNNReal • kernel_quotient_path_construction E.w.W (reduce_mod_prime_power E (j + 1) V))
      ≤ ∑ j ∈ Finset.range r, (σ j - σ (j + 1)) * δ := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [normed_smul_metric_space.dist_smul_nnreal, hΔ]
        exact mul_le_mul_of_nonneg_left (hδ j (Finset.mem_range.1 hj)) (sub_nonneg.2 (hσ (Nat.le_succ j)))
    _ = (σ 0 - σ r) * δ := by
        rw [← Finset.sum_mul, Finset.range_eq_Ico, telescoping_sum_differences σ (Nat.zero_le r)]
    _ ≤ E.A * δ := by
        rw [h0 r le_rfl, sub_zero]
        exact mul_le_mul_of_nonneg_right (hA 0) h_delta_nonneg_3

theorem squared_norm_upper_bound_main_energy_and_height_bounds (E : main_structure_spectral_character_approximation L) {r q : ℕ} (σ : ℕ → ℝ) (X : product_finite_type → vec_mod_q E.w.D q)
    (V : product_finite_type → vec_mod_q E.w.D (E.P ^ r)) (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hA : ∀ j, σ j ≤ E.A)
    (hU : uniform_random_variable V) {δ : ℝ} (h_delta_nonneg_3 : 0 ≤ δ)
    (hδ : ∀ j < r, dist (kernel_quotient_path_construction E.w.W (E.lift_to_power (j + 1) X)) (kernel_quotient_path_construction E.w.W (reduce_mod_prime_power E (j + 1) V)) ≤ δ) :
    norm_from_origin (E.weighted_sum_motive σ r X) ^ 2 ≤
      Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 +
        E.A * δ * (2 * Real.sqrt (Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2) +
          E.A * δ) := by
  set B := Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 with hB
  have hC := height_bound_sigma_weighted E σ hσ h0 hU
  have hd := approximation_error_bound_main_energy_and_height_bounds E σ X V hσ h0 hA h_delta_nonneg_3 hδ
  have quadratic_form_real_part_nonnegativity : 0 ≤ norm_from_origin (weighted_divisor_sum E σ V) := dist_nonneg
  have hB0 : 0 ≤ B := (sq_nonneg _).trans hC
  have hs : norm_from_origin (weighted_divisor_sum E σ V) ≤ Real.sqrt B := Real.le_sqrt_of_sq_le hC
  have ht : norm_from_origin (E.weighted_sum_motive σ r X) ≤ Real.sqrt B + E.A * δ := by
    have := dist_triangle (E.weighted_sum_motive σ r X) (weighted_divisor_sum E σ V) 0
    unfold norm_from_origin
    linarith [show dist (weighted_divisor_sum E σ V) 0 = norm_from_origin (weighted_divisor_sum E σ V) from rfl]
  have hP0 : 0 ≤ norm_from_origin (E.weighted_sum_motive σ r X) := dist_nonneg
  have hsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB0
  have a_delta_bound : 0 ≤ (E.A : ℝ) * δ := mul_nonneg E.A.2 h_delta_nonneg_3
  calc norm_from_origin (E.weighted_sum_motive σ r X) ^ 2 ≤ (Real.sqrt B + E.A * δ) ^ 2 := pow_le_pow_left₀ hP0 ht 2
    _ = B + E.A * δ * (2 * Real.sqrt B + E.A * δ) := by rw [add_sq, hsq]; ring

end spectral_character_approximation.main_structure_spectral_character_approximation.main_energy_and_height_bounds

end
