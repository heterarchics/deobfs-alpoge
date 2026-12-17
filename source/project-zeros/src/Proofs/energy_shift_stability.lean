module

public import Proofs.spectral_approximation_main
public import Proofs.bilinear_distance_bounds
public import Proofs.bilinear_form_lipschitz_bounds
public import Proofs.reduction_map_commutes

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.vertex_modification_approximation_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem energy_shift_stability (E : main_structure_spectral_character_approximation L) (k : ℕ) {w u v u' : E.w.W.M.F} (hw : w.step_mean = 0) (hu : u.step_mean = 0)
    (boolean_component_weight : v.step_mean = 0) (hu' : u'.step_mean = 0) {ε : ℝ} (hwn : norm_from_origin w ≤ E.Z) (v_none_eq_x : norm_from_origin v ≤ E.Z)
    (h_main_bound_3 : inner_product_form (E.S.residual_map u) (E.S.residual_map v) ≤ (E.Z ^ (2 * k + 6))⁻¹) (huv : -ε ≤ inner_product_form u v) (hwv : -ε ≤ inner_product_form w v)
    (hdist : dist (u ⊞₂ v) u' ≤ ε) (hε : ε ≤ (E.Z ^ (2 * k + 6))⁻¹) (hβ : E.Z ^ (2 * k + 6) ≤ E.g.β) :
    E.S.b w (E.S.base_point (E.A • u)) ≤ E.S.b w (E.S.base_point (E.A • u')) + E.g.β * (E.Z ^ k)⁻¹ := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_z_nonneg : 0 < E.Z := by linarith
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := by
    unfold main_structure_spectral_character_approximation.A
    rw [Real.coe_toNNReal _ (by positivity)]
  have monomial_degree_lt : (E.A • u).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hu, mul_zero]
  have h_convolution_2 : (E.A • v).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, boolean_component_weight, mul_zero]
  have h_mult_ideal_power : (E.A • u').step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hu', mul_zero]
  have step_mean_zero_3 : (E.A • u ⊞₂ E.A • v).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, monomial_degree_lt, h_convolution_2, add_zero]
  have h1 := spectral_character_approximation.dense_embedding_data.bilinear_lower_bound_lattice_pairing_reduction E.S.res hw monomial_degree_lt h_convolution_2
  have h2 := additive_combinatorics_sieve.b_joint_lipschitz E.S.pair_equiv_fin_mul hw hw step_mean_zero_3 h_mult_ideal_power
  rw [dist_self, zero_mul, add_zero, ← normed_smul_metric_space.smul_dist_add, normed_smul_metric_space.dist_smul_nnreal] at h2
  have h_reduce_2 : (E.S.res.field_map (E.A • u)).is_rat_of = E.A • E.S.residual_map u := by
    rw [additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.commutes_with_smul, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve]
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, (additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.restriction_preserves_invariants _ u).1, hu, mul_zero]
  have hrv : (E.S.res.field_map (E.A • v)).is_rat_of = E.A • E.S.residual_map v := by
    rw [additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.commutes_with_smul, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve]
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, (additive_combinatorics_sieve.Field.reduction_data_field_valuation_galois.restriction_preserves_invariants _ v).1, boolean_component_weight, mul_zero]
  rw [h_reduce_2, hrv, normed_smul_metric_space.smul_invariant_dist, normed_smul_metric_space.smul_invariant_dist, normed_smul_metric_space.inner_smul_right_normed_cone_structure, normed_smul_metric_space.norm_smul_nnreal, hA] at h1
  rw [hA] at h2
  set a : ℝ := E.g.β * E.Z with ha
  set conditional_vector_map : ℝ := E.Z ^ k with term_ygtwpo
  set zp : ℝ := E.Z ^ (2 * k + 6) with h_zp_def
  have h_inv_pow_nonneg_2 : 1 ≤ conditional_vector_map := one_le_pow₀ (by linarith)
  have h_z_pow_eq : zp = conditional_vector_map ^ 2 * E.Z ^ 6 := by
    rw [h_zp_def, term_ygtwpo, ← pow_mul, ← pow_add]; ring_nf
  have hZ2 : (32 : ℝ) ≤ E.Z ^ 2 := by
    calc (32 : ℝ) ≤ 100 ^ 2 := by norm_num
      _ ≤ E.Z ^ 2 := pow_le_pow_left₀ (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds 2
  have h_cubic_bound_10 : (4 : ℝ) ≤ E.Z ^ 4 := by
    calc (4 : ℝ) ≤ 100 ^ 4 := by norm_num
      _ ≤ E.Z ^ 4 := pow_le_pow_left₀ (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds 4
  have h_z_pow_bound : (4 : ℝ) ≤ E.Z ^ 5 := by
    calc (4 : ℝ) ≤ 100 ^ 5 := by norm_num
      _ ≤ E.Z ^ 5 := pow_le_pow_left₀ (by norm_num) one_point_weighted_sum_probabilistic_independence_bounds 5
  have h_param_12 : 32 * E.Z ^ 4 ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left hZ2 (pow_pos h_z_nonneg 4).le
    calc 32 * E.Z ^ 4 = E.Z ^ 4 * 32 := by ring
      _ ≤ E.Z ^ 4 * E.Z ^ 2 := this
      _ = E.Z ^ 6 := by ring
  have iterate_height_growth : 4 * E.Z ^ 2 ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left h_cubic_bound_10 (pow_pos h_z_nonneg 2).le
    calc 4 * E.Z ^ 2 = E.Z ^ 2 * 4 := by ring
      _ ≤ E.Z ^ 2 * E.Z ^ 4 := this
      _ = E.Z ^ 6 := by ring
  have jac_det_field : 4 * E.Z ≤ E.Z ^ 6 := by
    have := mul_le_mul_of_nonneg_left h_z_pow_bound h_z_nonneg.le
    calc 4 * E.Z = E.Z * 4 := by ring
      _ ≤ E.Z * E.Z ^ 5 := this
      _ = E.Z ^ 6 := by ring
  have h_mul_le_3 := mul_le_mul_of_nonneg_right h_inv_pow_nonneg_2 (pow_pos h_z_nonneg 6).le
  have zp_ne_zero : 0 < zp := by positivity
  have dual_alg_hom : 0 < zp⁻¹ := inv_pos.2 zp_ne_zero
  have h_beta_inv_ge_one : 1 ≤ E.g.β * zp⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ zp_ne_zero]; linarith
  have hε0 : -ε ≤ ε := by
    have := dist_nonneg (x := u ⊞₂ v) (y := u'); linarith
  have norm_nonneg_3 : 0 ≤ norm_from_origin w := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 w
  have h_norm_nonneg_5 : 0 ≤ norm_from_origin v := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 v
  have ha0 : 0 < a := by positivity
  set D := 2 * (a * a * inner_product_form (E.S.residual_map u) (E.S.residual_map v) - a * a * inner_product_form u v + 2 * (a * norm_from_origin v)) with hD
  have hD1 : D ≤ 4 * (a * a) * zp⁻¹ + 4 * a * E.Z := by
    have e1 : a * a * inner_product_form (E.S.residual_map u) (E.S.residual_map v) ≤ a * a * zp⁻¹ := mul_le_mul_of_nonneg_left h_main_bound_3 (by positivity)
    have e2 : -(a * a * inner_product_form u v) ≤ a * a * zp⁻¹ := by
      have := mul_le_mul_of_nonneg_left huv (by positivity : (0 : ℝ) ≤ a * a)
      nlinarith [mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ a * a)]
    have eval_rename_sum_inr_eq_aeval_map : a * norm_from_origin v ≤ a * E.Z := mul_le_mul_of_nonneg_left v_none_eq_x ha0.le
    linarith
  have local_cont_diff_congruence_2 : E.Z ^ 2 * D ≤ 8 * E.g.β ^ 2 * E.Z ^ 4 * zp⁻¹ := by
    have bounded_rational_projection_from_linear_map : 4 * a * E.Z ≤ 4 * (a * a) * zp⁻¹ := by
      have : a * E.Z ≤ a * E.Z * (E.g.β * zp⁻¹) := le_mul_of_one_le_right (by positivity) h_beta_inv_ge_one
      have bounded_height_and_index_main_implication : a * E.Z * (E.g.β * zp⁻¹) = a * a * zp⁻¹ := by rw [ha]; ring
      linarith
    have := mul_le_mul_of_nonneg_left (hD1.trans (by linarith : 4 * (a * a) * zp⁻¹ + 4 * a * E.Z ≤
      8 * (a * a) * zp⁻¹)) (sq_nonneg E.Z)
    calc E.Z ^ 2 * D ≤ E.Z ^ 2 * (8 * (a * a) * zp⁻¹) := this
      _ = 8 * E.g.β ^ 2 * E.Z ^ 4 * zp⁻¹ := by rw [ha]; ring
  have hsq : norm_from_origin w * Real.sqrt D ≤ E.g.β * conditional_vector_map⁻¹ / 2 := by
    have hY : 0 ≤ E.g.β * conditional_vector_map⁻¹ / 2 := by positivity
    have h_witness_54 : norm_from_origin w * Real.sqrt D ≤ Real.sqrt (E.Z ^ 2 * D) := by
      rcases le_or_gt D 0 with hD0 | hD0
      · rw [Real.sqrt_eq_zero_of_nonpos hD0, mul_zero]; exact Real.sqrt_nonneg _
      · rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h_z_nonneg.le]
        exact mul_le_mul_of_nonneg_right hwn (Real.sqrt_nonneg _)
    refine h_witness_54.trans ?_
    rw [show E.g.β * conditional_vector_map⁻¹ / 2 = Real.sqrt ((E.g.β * conditional_vector_map⁻¹ / 2) ^ 2) from (Real.sqrt_sq hY).symm]
    refine Real.sqrt_le_sqrt (local_cont_diff_congruence_2.trans ?_)
    rw [h_z_pow_eq]
    have h_conditional_pos : 0 < conditional_vector_map := by linarith
    rw [div_pow, mul_pow, inv_pow, mul_inv]
    rw [show 8 * E.g.β ^ 2 * E.Z ^ 4 * ((conditional_vector_map ^ 2)⁻¹ * (E.Z ^ 6)⁻¹) = E.g.β ^ 2 * (conditional_vector_map ^ 2)⁻¹ * (8 * E.Z ^ 4 / E.Z ^ 6) by
      field_simp]
    rw [show E.g.β ^ 2 * (conditional_vector_map ^ 2)⁻¹ / 2 ^ 2 = E.g.β ^ 2 * (conditional_vector_map ^ 2)⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have l_ne_one : a * ε ≤ E.g.β * conditional_vector_map⁻¹ / 4 := by
    have : a * ε ≤ a * zp⁻¹ := mul_le_mul_of_nonneg_left hε ha0.le
    refine this.trans ?_
    rw [ha, h_z_pow_eq]
    have h_conditional_pos : 0 < conditional_vector_map := by linarith
    rw [show E.g.β * E.Z * (conditional_vector_map ^ 2 * E.Z ^ 6)⁻¹ = E.g.β * conditional_vector_map⁻¹ * (E.Z / (conditional_vector_map * E.Z ^ 6)) by field_simp]
    rw [show E.g.β * conditional_vector_map⁻¹ / 4 = E.g.β * conditional_vector_map⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have linear_le_tower : norm_from_origin w * (a * dist (u ⊞₂ v) u') ≤ E.g.β * conditional_vector_map⁻¹ / 4 := by
    have : norm_from_origin w * (a * dist (u ⊞₂ v) u') ≤ E.Z * (a * zp⁻¹) :=
      mul_le_mul hwn (mul_le_mul_of_nonneg_left (hdist.trans hε) ha0.le) (by positivity) h_z_nonneg.le
    refine this.trans ?_
    rw [ha, h_z_pow_eq]
    have h_conditional_pos : 0 < conditional_vector_map := by linarith
    rw [show E.Z * (E.g.β * E.Z * (conditional_vector_map ^ 2 * E.Z ^ 6)⁻¹) = E.g.β * conditional_vector_map⁻¹ * (E.Z ^ 2 / (conditional_vector_map * E.Z ^ 6)) by
      field_simp]
    rw [show E.g.β * conditional_vector_map⁻¹ / 4 = E.g.β * conditional_vector_map⁻¹ * (1 / 4) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h_w_eq_v : -(a * inner_product_form w v) ≤ a * ε := by
    have := mul_le_mul_of_nonneg_left hwv ha0.le
    linarith only [this]
  have h_coeff_eq_5 : E.S.b w (E.S.base_point (E.A • u)) + a * inner_product_form w v - norm_from_origin w * Real.sqrt D ≤
      E.S.b w (E.S.base_point (E.A • (u ⊞₂ v))) := by
    rw [normed_smul_metric_space.smul_dist_add]; exact h1
  have h2' : E.S.b w (E.S.base_point (E.A • (u ⊞₂ v))) - E.S.b w (E.S.base_point (E.A • u')) ≤
      norm_from_origin w * (a * dist (u ⊞₂ v) u') := (abs_sub_le_iff.1 h2).1
  linarith only [h_coeff_eq_5, h2', hsq, l_ne_one, linear_le_tower, h_w_eq_v]

end spectral_character_approximation.main_structure_spectral_character_approximation.vertex_modification_approximation_bound

end
