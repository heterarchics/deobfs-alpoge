module

public import Proofs.sieve_hypothesis_bundle
public import Proofs.step_count_height_bounds
public import Proofs.locality_smoothed_measure
public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.uniform_independence_norm

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.mean_square_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem mean_square_bound_single {q : ℕ} [NeZero q] {a : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, structure_with_cell_distance_bound w sc q (a x))
    (hζ : ∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ x)) (X : product_finite_type → σ → ZMod q) (hX : uniform_random_variable X) :
    norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction).Y X) ^ 2 ≤
      ∑ x, weighted_integral_sum_additive_combinatorics_sieve sc.n (a x) (a x) + (Fintype.card σ : ℝ) / sc.T := by
  have hX' : uniform_random_variable fun o (x : σ) => (fun x o => X o x) x o := hX
  obtain ⟨hu, hI⟩ := indep_pi_iff.1 hX'
  have hreg := (block_2 (A := w.A) hI (x := fun x => (ζ x).Y fun o => X o x)
    (y := fun x => (ζ x).Y fun o => X o x) (fun x => ⟨(ζ x).mean _ (hu x), (ζ x).fix _ (hu x)⟩)
    (fun x => ⟨(ζ x).mean _ (hu x), (ζ x).fix _ (hu x)⟩)).2.1
  have hY : (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction).Y X = span_of_finset_pairwise Finset.univ fun x => (ζ x).Y fun o => X o x := rfl
  rw [hY, hreg]
  have hc : (Fintype.card σ : ℝ) / sc.T = ∑ _x : σ, 1 / sc.T := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  rw [hc, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h := (hζ x).sq_norm_eq_integral_sq _ (hu x)
  linarith [le_abs_self (norm_from_origin ((ζ x).Y fun o => X o x) ^ 2 - weighted_integral_sum_additive_combinatorics_sieve sc.n (a x) (a x))]

theorem mean_square_bound_boxed {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q q' : ℕ} [NeZero q]
    [NeZero q'] {a : integral_section_main Φ β r → ℕ → ℝ → ℝ≥0} (ζ : ∀ x, structure_with_cell_distance_bound w sc q (a x)) (hζ : ∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ x))
    (v : option_int_type) (Z : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => q') (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    norm_from_origin ((half_sum_def v q' (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction)).Y Z) ^ 2 ≤
      ∑ x, weighted_integral_sum_additive_combinatorics_sieve sc.n (a x) (a x) + (Fintype.card (integral_section_main Φ β r) : ℝ) / sc.T := by
  set S := ∑ x, weighted_integral_sum_additive_combinatorics_sieve sc.n (a x) (a x) + (Fintype.card (integral_section_main Φ β r) : ℝ) / sc.T
  set ρ : ℝ≥0 := (total_step_count β r : ℝ≥0)
  set Y := approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction
  have hS : 0 ≤ S := by
    have hpos : ∀ X : product_finite_type → integral_section_main Φ β r → ZMod q, uniform_random_variable X → 0 ≤ S := fun X hX =>
      le_trans (sq_nonneg _) (mean_square_bound_single ζ hζ X hX)
    by_cases h : ∃ X : product_finite_type → integral_section_main Φ β r → ZMod q, uniform_random_variable X
    · obtain ⟨X, hX⟩ := h
      exact hpos X hX
    · have hsum : 0 ≤ ∑ x, weighted_integral_sum_additive_combinatorics_sieve sc.n (a x) (a x) := Finset.sum_nonneg fun x _ => by
        unfold weighted_integral_sum_additive_combinatorics_sieve
        refine Finset.sum_nonneg fun m _ => setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
        have : (0 : ℝ) < μ := hμ
        positivity
      have hT : 0 ≤ (Fintype.card (integral_section_main Φ β r) : ℝ) / sc.T := by
        have := sc.sc_T_lower_bound
        positivity
      linarith
  have hF : y_common_value (approximation_data_field_sieve_construction.smul ρ Y) ≤ ρ * Real.sqrt S := by
    unfold y_common_value
    split_ifs with h
    · change norm_from_origin (ρ • Y.Y h.choose) ≤ _
      rw [norm_smul_nnreal]
      refine mul_le_mul_of_nonneg_left ?_ ρ.2
      rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
      exact Real.sqrt_le_sqrt (mean_square_bound_single ζ hζ _ h.choose_spec)
    · positivity
  have hE : norm_from_origin ((sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => q') v (2 * r : ℝ≥0) (approximation_data_field_sieve_construction.smul ρ Y)).Y Z) ≤ ρ * Real.sqrt S := by
    rw [← y_common_value_witness _ Z one_point_weighted_sum_probabilistic_independence_bounds]
    exact (sieve_equidistribution.transform_does_not_increase_complexity _ _ _).trans hF
  have hL : norm_from_origin ((half_sum_def v q' Y).Y Z) ≤ Real.sqrt S := by
    change norm_from_origin (ρ⁻¹ • _) ≤ _
    rw [norm_smul_nnreal]
    by_cases hρ : ρ = 0
    · rw [hρ]
      simp
    · calc ((ρ⁻¹ : ℝ≥0) : ℝ) * norm_from_origin ((sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => q') v (2 * r : ℝ≥0) (approximation_data_field_sieve_construction.smul ρ Y)).Y Z)
          ≤ ((ρ⁻¹ : ℝ≥0) : ℝ) * (ρ * Real.sqrt S) := mul_le_mul_of_nonneg_left hE (ρ⁻¹).2
        _ = Real.sqrt S := by
          rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]
  calc norm_from_origin ((half_sum_def v q' Y).Y Z) ^ 2 ≤ Real.sqrt S ^ 2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) hL 2
    _ = S := Real.sq_sqrt hS

theorem inverse_T_le_density {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) : 1 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 := by
  have h1 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h0 : (0 : ℝ) ≤ sc.T := by linarith
  unfold zmod_equidistribution_main.sieve_decay_power
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0, one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

theorem uniform_mean_square_bound : ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {q select_dimension : ℕ} [NeZero q] [NeZero select_dimension] {a : integral_section_main Φ β r → ℕ → ℝ → ℝ≥0},
    zmod_equidistribution_main.sieve_condition sc → (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ ζ : ∀ x : integral_section_main Φ β r, structure_with_cell_distance_bound w sc q (a x), (∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ x)) →
      ∀ (v : option_int_type) (Z : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension), uniform_random_variable Z →
        norm_from_origin ((half_sum_def v select_dimension (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction)).Y Z) ^ 2 ≤
          ∑ x, additive_combinatorics_sieve.weighted_integral_sum_additive_combinatorics_sieve sc.n (a x) (a x) + C * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * (Fintype.card (integral_section_main Φ β r) : ℝ) := by
  refine ⟨1, ?_⟩
  intro w sc β r Φ _ _ q select_dimension _ _ a hT _ ζ hζ v Z one_point_weighted_sum_probabilistic_independence_bounds
  have h := mean_square_bound_boxed ζ hζ v Z one_point_weighted_sum_probabilistic_independence_bounds
  have hc : (0 : ℝ) ≤ (Fintype.card (integral_section_main Φ β r) : ℝ) := Nat.cast_nonneg _
  have he : (Fintype.card (integral_section_main Φ β r) : ℝ) / sc.T ≤ 1 * zmod_equidistribution_main.sieve_decay_power sc 6 ^ 2 * (Fintype.card (integral_section_main Φ β r) : ℝ) := by
    rw [div_eq_mul_one_div, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (inverse_T_le_density hT) hc
  linarith

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.mean_square_bounds
