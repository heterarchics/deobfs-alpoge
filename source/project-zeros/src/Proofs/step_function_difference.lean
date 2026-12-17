module

public import Proofs.node_poly_submodule_lift
public import Proofs.neron_embedding_fullness

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds.step_function_difference_bound

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations normed_smul_metric_space

theorem step_function_difference_leq_squared {A : matroid_structure_entropy_decomposition_determinant_3} {z : A.M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) :
    finite_strict_complete_distance.is_pow_of_succ (z.step 1) + 1 - finite_strict_complete_distance.is_pow_of_succ (z.step 0) ≤ norm_from_origin z ^ 2 := by
  classical
  obtain ⟨hc, -, -⟩ := hz
  have complex_sign_to_zmod2 : ∀ S : A.M.Sub Unit, entropy_decomposition_determinant.val S = finite_strict_complete_distance.is_pow_of_succ S := fun S => finite_strict_complete_distance.val_unfold S
  have top_val_eq : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := by
    rw [entropy_decomposition_determinant.top_val, complex_sign_to_zmod2, approximate_embedding_pairing.rank_top_formula A Unit]
    simp
  have h1 : finite_strict_complete_distance.is_pow_of_succ (z.step 1) = z.pushforward_measure.real (Set.Ici 1) := by
    rw [step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, complex_sign_to_zmod2]
  have h0 : ∀ ε : ℝ, 0 < ε → ε < 1 → 1 - finite_strict_complete_distance.is_pow_of_succ (z.step 0) = z.pushforward_measure.real (Set.Iio (-1 + ε)) := by
    intro ε hε hε'
    have hce : ⌈(-1 + ε : ℝ)⌉ = 0 := by
      rw [Int.ceil_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [step_function_structure_entropy_decomposition_determinant.real_iio_eq_total_minus_step, top_val_eq, hc (-1 + ε), hce, Int.cast_zero, complex_sign_to_zmod2]
  have hsq : MeasureTheory.Integrable (fun a : ℝ => a ^ 2) z.pushforward_measure := (step_function_structure_entropy_decomposition_determinant.identity_memLp_two z).integrable_sq
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 →
      z.pushforward_measure.real (Set.Ici 1) + (1 - ε) ^ 2 * z.pushforward_measure.real (Set.Iio (-1 + ε)) ≤ norm_from_origin z ^ 2 := by
    intro ε hε hε'
    rw [step_function_structure_entropy_decomposition_determinant.second_moment_as_integral]
    have hI1 : MeasureTheory.Integrable ((Set.Ici (1 : ℝ)).indicator (1 : ℝ → ℝ)) z.pushforward_measure :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici
    have hI2 : MeasureTheory.Integrable ((Set.Iio (-1 + ε)).indicator (1 : ℝ → ℝ)) z.pushforward_measure :=
      (MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Iio
    rw [← MeasureTheory.integral_indicator_one measurableSet_Ici,
      ← MeasureTheory.integral_indicator_one measurableSet_Iio, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add hI1 (hI2.const_mul _)]
    refine MeasureTheory.integral_mono (hI1.add (hI2.const_mul _)) hsq fun a => ?_
    simp only [Set.indicator, Pi.one_apply, Set.mem_Ici, Set.mem_Iio]
    split_ifs with ha hb hb
    · linarith
    · nlinarith
    · nlinarith
    · nlinarith [sq_nonneg a]
  have hB : 0 ≤ 1 - finite_strict_complete_distance.is_pow_of_succ (z.step 0) := by
    rw [h0 (1 / 2) (by norm_num) (by norm_num)]
    exact MeasureTheory.measureReal_nonneg
  rw [h1]
  set B := 1 - finite_strict_complete_distance.is_pow_of_succ (z.step 0) with b_def
  by_contra hlt
  push Not at hlt
  set δ := z.pushforward_measure.real (Set.Ici 1) + B - norm_from_origin z ^ 2 with hδ
  have h_delta_nonneg_3 : 0 < δ := by
    rw [hδ]
    linarith
  set ε := min (1 / 2 : ℝ) (δ / (4 * (B + 1))) with set_eps
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos h_delta_nonneg_3 (by linarith))
  have epsilon_minus_one_mem : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h_eps_b_bound : ε * (B + 1) ≤ δ / 4 := by
    have := min_le_right (1 / 2 : ℝ) (δ / (4 * (B + 1)))
    rw [← set_eps] at this
    calc ε * (B + 1) ≤ δ / (4 * (B + 1)) * (B + 1) := mul_le_mul_of_nonneg_right this (by linarith)
      _ = δ / 4 := by field_simp
  have hk := key ε hε0 epsilon_minus_one_mem
  rw [← h0 ε hε0 epsilon_minus_one_mem] at hk
  have h_param_bounds_3 : (1 - 2 * ε) * B ≤ (1 - ε) ^ 2 * B := by nlinarith [mul_nonneg (sq_nonneg ε) hB]
  nlinarith

end spectral_character_approximation.arithmetic_geometry_heights.pullback_submodule_and_distance_bounds.step_function_difference_bound
