import Proofs.convolution_index_submodularity
import Proofs.amgm_bilinear_bounds

open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms bounded_height_framework.E.global_zeta_properties

theorem local_convolution_subadditivity_implies_quadratic_bound (non_injectivity_valuation_under_equivariance : modular_lattice_convolution.prime_delta_bound) : bilinear_form_bound_bilinear_form_box_bounds := by
  intro A q w Θ R N m mono_product_construction h_mono_product hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.prime_subgroup q).atom_2 ((A.prime_subgroup q).scale_selection (m • w)) = 0 := ((A.prime_subgroup q).norm_map_lipschitz_and_bilinear_bounds (m • w) (m • w)).2.1
  have complement_wrt_subalgebra_sup : step_function_is_staircase ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := bounded_iff.2 (by simpa using hw.smul N)
  have mΘ : step_function_is_staircase Θ 1 ((N * R : ℕ) : ℝ) :=
    (bounded_iff.2 hΘ).delta_bounded_monotone (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := non_injectivity_valuation_under_equivariance A one_pos (mono_product_construction.smul _) h_mono_product complement_wrt_subalgebra_sup mΘ q _ hvol
  have h1 := ((A.prime_subgroup q).parallelogram_and_inner_product_inequality ((N : ℝ≥0) • w) (m • w)).1
  rw [step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, smul_distance_invariant, dist_self_eq_norm_sq] at h1
  have h2 := (abs_le.1 ((A.prime_subgroup q).busemann_b_abs_bound ((N : ℝ≥0) • w ⊞₂ Θ) ((A.prime_subgroup q).scale_selection (m • w)))).2
  rw [(A.prime_subgroup q).norm_map_distance_to_origin, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, norm_smul_normed_cone_structure] at h2
  have h3 := (A.prime_subgroup q).b_scalar_linearity m 0 Θ ((A.prime_subgroup q).scale_selection (m • w))
  rw [step_function_structure_entropy_decomposition_determinant.shift_zero_eq_id_orthogonal_pair_lattice_steps] at h3
  have hsq := norm_add_sq_x ((N : ℝ≥0) • w.shift_by_neg_mean) Θ.shift_by_neg_mean
  rw [← step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, sup_norm_additivity, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, norm_smul_normed_cone_structure, bregman_smul_left] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have quadratic_bound := amgm_quadratic_inequality (W := norm_from_origin w.shift_by_neg_mean) (B := norm_from_origin ((N : ℝ≥0) • w ⊞₂ Θ).shift_by_neg_mean) (I := inner_product_form w.shift_by_neg_mean Θ.shift_by_neg_mean)
    (T := norm_from_origin Θ.shift_by_neg_mean) hN' hsq
  unfold witt_vector_structure_algebraic_number_theory_minkowski.bilinear_form_difference_local_relation_admissible_filter
  rw [h3, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.smul_orthogonal_pair_lattice_steps, smul_distance_invariant]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.prime_subgroup q).b Θ ((A.prime_subgroup q).scale_selection (m • w)) ≤ A.B.Sub_scaled q ((N : ℝ≥0) • w) Θ
      + m * norm_from_origin w.shift_by_neg_mean * norm_from_origin ((N : ℝ≥0) • w ⊞₂ Θ).shift_by_neg_mean - N * m * norm_from_origin w.shift_by_neg_mean ^ 2 := by
    nlinarith
  have exponential_inverse_for_level_two := mul_le_mul_of_nonneg_left quadratic_bound (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * norm_from_origin Θ.shift_by_neg_mean ^ 2 / (2 * N)) = m * m * (norm_from_origin Θ.shift_by_neg_mean ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
