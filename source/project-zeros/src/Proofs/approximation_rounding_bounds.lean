module
public import Proofs.box_character_product
public import Proofs.multidimensional_sieve_approximation
import Proofs.sl2_approximation
import Proofs.rational_approximation_projection
import Proofs.step_projection_volume
import Proofs.normed_cone_structure
import Proofs.sup_convolution_approximation
import Proofs.step_function_operations
import Proofs.projection_orth_decomp
import Proofs.admissible_density_projection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.approximation_bounds_3

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

private theorem scaling_at_integer_is_identity {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {u : w.A.M.F} {R : ℕ} (hu : step_function_threshold_probabilistic_independence_bounds u (R : ℝ)) :
    u.is_rat_trunc (R : ℝ≥0) = u := by
  obtain ⟨h1, h2⟩ := hu
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    exact c1
  · rfl
  · symm
    apply h2
    push_cast at c2
    linarith

private theorem dist_bound_after_rounding {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {u x : w.A.M.F} {R : ℕ} (hu : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations u R) {e : ℝ}
    (h_tendsto_sum : dist u x ≤ e) : dist u (matrix_step_filtration_foundations.trunc_id_of_bounded R x) ≤ e + 1 := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have inverse_complexity_factor : dist (x.is_rat_trunc (R : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R x) ≤ 1 := by
    have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos (x.is_rat_trunc (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist u (x.is_rat_trunc (R : ℝ≥0)) ≤ e := by
    have h := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (R : ℝ≥0)).dist_le_mul u x
    rw [scaling_at_integer_is_identity (additive_combinatorics_sieve.integrality_transfer hu)] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans h_tendsto_sum
  linarith [dist_triangle u (x.is_rat_trunc (R : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R x)]

theorem approximation_existence_with_bounds {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {x : w.A.M.F} {ρ B o : ℝ} (h : w.approximation_sequence x ρ B o) {t : ℝ≥0} (ht : 1 ≤ t)
    {R : ℕ} (hR : t * (ρ + o) + 4 ≤ R) :
    ∃ z : w.A.M.F, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R ∧ w.A.finite_step_range_condition z ∧ w.d.D z ≤ t * B ∧ dist z (t • x) ≤ t * o + 4 ∧
      dist z (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • x)) ≤ 3 * (t * o) + 10 := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  obtain ⟨y, hy, hyx⟩ := h
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by linarith
  have ho : 0 ≤ o := dist_nonneg.trans hyx
  have hto : (0 : ℝ) ≤ t * o := mul_nonneg height_of_finite_family_nonneg.le ho
  have h_val_zero : (t : ℝ) * ρ + 2 * 1 ≤ R := by
    have := mul_add (t : ℝ) ρ o
    linarith
  obtain ⟨u, hfin, h_shifted_arg_fin, hD, hdist, -⟩ := IsRat.quantize_step w.f_prime_additive (hy.smul w.f_prime_additive t) (δ := 1)
    (R' := (R : ℝ)) one_pos h_val_zero
  have hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations u R := by
    obtain ⟨hs, hr⟩ := h_shifted_arg_fin
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 ((R : ℝ) + 1) (by linarith)
  have box_extension_bound : dist u (t • x) ≤ t * o + 2 := by
    have h1 : dist (t • y) (t • x) ≤ t * o := by
      rw [normed_smul_metric_space.dist_smul_nnreal]
      exact mul_le_mul_of_nonneg_left hyx t.2
    linarith [dist_triangle u (t • y) (t • x)]
  have hint := dist_bound_after_rounding hz box_extension_bound
  exact ⟨u, hz, hfin, hD, by linarith, by linarith⟩

end spectral_character_approximation.global_zeta_properties.approximation_bounds_3
