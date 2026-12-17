import Proofs.bilinear_form_invariance
import Proofs.pi_submodule_lattice
import Proofs.delta_bounded_paths

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.global_zeta_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.adelic_structure normed_smul_metric_space

theorem sup_map_preserves_join {L : Type*} [valued_complete_lattice L] (u v : step_function_structure_entropy_decomposition_determinant L) : u.shift_by_neg_mean ⊞₂ v.shift_by_neg_mean = (u ⊞₂ v).shift_by_neg_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm, step_function_structure_entropy_decomposition_determinant.shift_join_commute, normed_smul_metric_space.add2_comm,
    step_function_structure_entropy_decomposition_determinant.shift_add_compose_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

theorem quadratic_inequality_bound_group_action_invariance {W B I T N : ℝ} (hN : 0 < N) (h : B ^ 2 = (N * W) ^ 2 + T ^ 2 + 2 * (N * I)) :
    W * B ≤ N * W ^ 2 + I + T ^ 2 / (2 * N) := by
  have key : N * (W * B) ≤ N * (N * W ^ 2 + I + T ^ 2 / (2 * N)) := by
    have e : N * (T ^ 2 / (2 * N)) = T ^ 2 / 2 := by field_simp
    rw [mul_add, mul_add, e]
    nlinarith [sq_nonneg (N * W - B)]
  exact le_of_mul_le_mul_left key hN

theorem deriv_ideal_of_power_series_well_defined : scaled_convexity_bound := by
  intro A d q w Θ R N m mono_product_construction h_mono_product hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.pl q).atom_2 ((A.pl q).scale_selection (m • w)) = 0 := ((A.pl q).norm_map_lipschitz_and_bilinear_bounds (m • w) (m • w)).2.1
  have complement_wrt_subalgebra_sup : step_function_is_staircase ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := bounded_iff.2 (by simpa using hw.smul N)
  have mΘ : step_function_is_staircase Θ 1 ((N * R : ℕ) : ℝ) :=
    (bounded_iff.2 hΘ).delta_bounded_monotone (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := d.bilinear_bound_sum one_pos (mono_product_construction.smul _) h_mono_product complement_wrt_subalgebra_sup mΘ q _ hvol
  have h1 := ((A.pl q).parallelogram_and_inner_product_inequality ((N : ℝ≥0) • w) (m • w)).1
  rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, smul_distance_invariant, dist_self_eq_norm_sq] at h1
  have h2 := (abs_le.1 ((A.pl q).busemann_b_abs_bound ((N : ℝ≥0) • w ⊞₂ Θ) ((A.pl q).scale_selection (m • w)))).2
  rw [(A.pl q).norm_map_distance_to_origin, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, norm_smul_normed_cone_structure] at h2
  have h3 := (A.pl q).b_scalar_linearity m 0 Θ ((A.pl q).scale_selection (m • w))
  rw [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps] at h3
  have hsq := norm_add_sq_x ((N : ℝ≥0) • w.shift_by_neg_mean) Θ.shift_by_neg_mean
  rw [← step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, sup_map_preserves_join, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, norm_smul_normed_cone_structure, bregman_smul_left] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have quadratic_bound := quadratic_inequality_bound_group_action_invariance (W := norm_from_origin w.shift_by_neg_mean) (B := norm_from_origin ((N : ℝ≥0) • w ⊞₂ Θ).shift_by_neg_mean) (I := inner_product_form w.shift_by_neg_mean Θ.shift_by_neg_mean)
    (T := norm_from_origin Θ.shift_by_neg_mean) hN' hsq
  unfold to_lex_ordering
  rw [h3, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, smul_distance_invariant]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.pl q).b Θ ((A.pl q).scale_selection (m • w)) ≤ A.Sub_scaled q ((N : ℝ≥0) • w) Θ
      + m * norm_from_origin w.shift_by_neg_mean * norm_from_origin ((N : ℝ≥0) • w ⊞₂ Θ).shift_by_neg_mean - N * m * norm_from_origin w.shift_by_neg_mean ^ 2 := by
    nlinarith
  have exponential_inverse_for_level_two := mul_le_mul_of_nonneg_left quadratic_bound (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * norm_from_origin Θ.shift_by_neg_mean ^ 2 / (2 * N)) = m * m * (norm_from_origin Θ.shift_by_neg_mean ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end bounded_height_framework.E.global_zeta_properties
