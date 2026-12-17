module

public import Proofs.sieve_weighted_bounds
public import Proofs.rat_integral_functional
public import Proofs.submodule_measure_validity
public import Proofs.approximation_bound_galois
public import Proofs.riemann_sum_norm_bounds
public import Proofs.projection_orth_decomp
public import Proofs.inner_product_boxplus_ops

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace rational_approximation_existence_2

theorem rational_approximation_of_box_plus (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {y z w_point z_value : w.W.M.F} {R₁ R₂ B₁ B₂ ε₁ ε₂ δ : ℝ}
    (hy : w.IsRat y R₁ B₁) (hz : w.IsRat z R₂ B₂) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (hN : is_nonpositive_on_special_set (w_point ⊞₂ z_value))
    (hd₁ : dist y w_point ≤ ε₁) (hd₂ : dist z z_value ≤ ε₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ u : w.W.M.F, w.IsRat u (w.supported_by_K_only * (R₁ + R₂ + 1))
        (B₁ + B₂ + 2 * w.supported_by_K_only * (R₁ + R₂ + 1) * Real.log (2 * (R₁ + R₂ + 1) / δ)) ∧
      norm_from_origin (proj_onto_set u) ≤ δ ∧ dist u (w_point ⊞₂ z_value) ≤ 4 * (w.supported_by_K_only + 1) * (ε₁ + ε₂ + 5 * δ) := by
  classical
  have hm := additive_combinatorics_sieve.Field.submodule_measure_validity.sub_unit_trivial w.toExt
  have r_nonneg : 0 ≤ R₁ + R₂ := by linarith
  set R : ℝ := R₁ + R₂ with r_def
  have h_r_nonneg : 0 < R := by linarith
  have hq : 0 ≤ 4 * δ / R := by positivity
  have hc0 : 0 ≤ 1 - 4 * δ / R := by
    rw [sub_nonneg, div_le_one h_r_nonneg]; linarith
  set c : ℝ≥0 := ⟨1 - 4 * δ / R, hc0⟩ with h_c_def_4
  have h_s_c_ne_zero : (c : ℝ) = 1 - 4 * δ / R := rfl
  have hc1 : (c : ℝ) ≤ 1 := by rw [h_s_c_ne_zero]; linarith
  have hcR : (c : ℝ) * R₁ + c * R₂ = R - 4 * δ := by
    rw [← mul_add, h_s_c_ne_zero, ← r_def]; field_simp
  have hB₁ : 0 ≤ B₁ := (additive_combinatorics_sieve.Field.Ext.functional_nonneg w.toExt hy.fin).trans hy.ht
  have hB₂ : 0 ≤ B₂ := (additive_combinatorics_sieve.Field.Ext.functional_nonneg w.toExt hz.fin).trans hz.ht
  have habs : |(c : ℝ) - ((1 : ℝ≥0) : ℝ)| = 4 * δ / R := by
    rw [h_s_c_ne_zero, NNReal.coe_one, show 1 - 4 * δ / R - 1 = -(4 * δ / R) by ring, abs_neg, abs_of_nonneg hq]
  have hdy : dist (c • y) y ≤ 4 * δ / R * R₁ := by
    have e := normed_smul_metric_space.dist_smul_eq c 1 y
    rw [one_smul] at e
    rw [e, habs]
    have hn : dist y 0 ≤ R₁ := (hy.range.ball_bounds hm).1
    exact mul_le_mul_of_nonneg_left hn hq
  have det_nonzero : dist (c • z) z ≤ 4 * δ / R * R₂ := by
    have e := normed_smul_metric_space.dist_smul_eq c 1 z
    rw [one_smul] at e
    rw [e, habs]
    have hn : dist z 0 ≤ R₂ := (hz.range.ball_bounds hm).1
    exact mul_le_mul_of_nonneg_left hn hq
  have hsum : 4 * δ / R * R₁ + 4 * δ / R * R₂ = 4 * δ := by
    rw [← mul_add, ← r_def]; field_simp
  have hy₁ := hy.smul c
  have hz₁ := hz.smul c
  have k_times_diff_lt_c : (c : ℝ) * R₁ ≤ R₁ := mul_le_of_le_one_left (by linarith) hc1
  have c_le_k_times_v : (c : ℝ) * R₂ ≤ R₂ := mul_le_of_le_one_left (by linarith) hc1
  have hS1 : (c : ℝ) * R₁ + 2 * δ ≤ R + 1 := by linarith
  have hS2 : (c : ℝ) * R₂ + 2 * δ ≤ R + 1 := by linarith
  obtain ⟨y', z', f, h1, h2, h3, h4, h5, -⟩ :=
    additive_combinatorics_sieve.Field.masking_structure.product_approximation_with_prime_weights w.tomasking_structure w.entropy_admissible.box hy₁ hz₁ hδ hS1 hS2
  set x : w.W.M.F := y' ⊞₂ z' with h_x_def
  have monomial_degree_lt : |y'.step_mean| ≤ 2 * δ := by
    have e := entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.abs_val_le_dist hm y' (c • y)
    rw [entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hy.mean, mul_zero, sub_zero] at e
    exact e.trans h1
  have h_convolution_2 : |z'.step_mean| ≤ 2 * δ := by
    have e := entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.abs_val_le_dist hm z' (c • z)
    rw [entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hz.mean, mul_zero, sub_zero] at e
    exact e.trans h2
  have h_deriv_on_ratfunc : |x.step_mean| ≤ 4 * δ := by
    rw [h_x_def, entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]
    exact (abs_add_le _ _).trans (by linarith)
  have hu := additive_combinatorics_sieve.Field.Ext.IsRat.is_rat_of h3 h4
  have h_nonvanishing_5 : (c : ℝ) * B₁ + c * B₂ ≤ B₁ + B₂ := by
    have := mul_le_of_le_one_left hB₁ hc1
    have := mul_le_of_le_one_left hB₂ hc1
    linarith
  have hu' : w.IsRat x.is_rat_of (R + 1) (B₁ + B₂ + w.supported_by_K_only * (R + 1) * Real.log (2 * (R + 1) / δ)) :=
    hu.mono (by linarith) (h5.trans (by linarith))
  have h_shift_dist : dist x.is_rat_of x ≤ 4 * δ := by
    have e := entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps hm x.is_rat_of x
    rw [entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.valuation_idempotent hm, dist_self, entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm] at e
    have hsq : dist x.is_rat_of x ^ 2 ≤ (4 * δ) ^ 2 := by
      rw [e]
      have := abs_le.mp h_deriv_on_ratfunc
      nlinarith
    nlinarith [dist_nonneg (x := x.is_rat_of) (y := x)]
  have hdx : dist x (w_point ⊞₂ z_value) ≤ ε₁ + ε₂ + 8 * δ := by
    have hb := entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities.op_lipschitz y' z' w_point z_value
    have t1 := dist_triangle y' (c • y) w_point
    have t2 := dist_triangle (c • y) y w_point
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := dist_triangle z' (c • z) z_value
    have symplectic_action_implies_matrix_en := dist_triangle (c • z) z z_value
    linarith
  have hε' : dist x.is_rat_of (w_point ⊞₂ z_value) ≤ ε₁ + ε₂ + 12 * δ :=
    (dist_triangle _ x _).trans (by linarith)
  obtain ⟨u, h_u_in_r, hud, bound_monotone_exponent⟩ :=
    additive_combinatorics_sieve.Field.field_galois_approximation.valuation_transform_cover.approx_rat_with_bound w hN ⟨x.is_rat_of, hu', hε'⟩ (by linarith) hδ (by linarith)
  refine ⟨u, h_u_in_r.mono le_rfl (le_of_eq (by ring)), bound_monotone_exponent, hud.trans ?_⟩
  have supported_by_k_3 : (1 : ℝ) ≤ w.supported_by_K_only + 1 := by linarith [w.entropy_admissible.hundred]
  have hε₁ : 0 ≤ ε₁ := (dist_nonneg).trans hd₁
  have hε₂ : 0 ≤ ε₂ := (dist_nonneg).trans hd₂
  have k := mul_le_mul_of_nonneg_right supported_by_k_3 (show 0 ≤ 3 * ε₁ + 3 * ε₂ + 8 * δ by linarith)
  nlinarith

end rational_approximation_existence_2

end spectral_character_approximation
