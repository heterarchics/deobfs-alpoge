import Proofs.convolution_index_submodularity
import Proofs.step_two_deriv_ideal

open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms bounded_height_framework.E.global_zeta_properties

theorem local_convolution_subadditivity_implies_quadratic_bound (non_injectivity_valuation_under_equivariance : modular_lattice_convolution.prime_delta_bound) : quadratic_form_bound_bilinear_form_box_bounds := by
  intro A q w Θ R N m twist_map h_mono_product hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.filter_add_step q).atom_2 ((A.filter_add_step q).nonunit_iff_valuation_lt_one (m • w)) = 0 := ((A.filter_add_step q).g_lipschitz_and_bilinear_bound (m • w) (m • w)).2.1
  have complement_wrt_subalgebra_sup : step_function_is_staircase ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := bounded_at_one_iff.2 (by simpa using hw.smul N)
  have mΘ : step_function_is_staircase Θ 1 ((N * R : ℕ) : ℝ) :=
    (bounded_at_one_iff.2 hΘ).monotone_in_R_step_function_discretization (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := non_injectivity_valuation_under_equivariance A one_pos (twist_map.smul _) h_mono_product complement_wrt_subalgebra_sup mΘ q _ hvol
  have h1 := ((A.filter_add_step q).inner_product_and_distance_inequality ((N : ℝ≥0) • w) (m • w)).1
  rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, bracket_group_invariant, norm_sq_eq_sq_norm] at h1
  have h2 := (abs_le.1 ((A.filter_add_step q).bilinear_form_bounded_by_norm_times_distance ((N : ℝ≥0) • w ⊞₂ Θ) ((A.filter_add_step q).nonunit_iff_valuation_lt_one (m • w)))).2
  rw [(A.filter_add_step q).dist_projection_to_origin_eq_norm, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, norm_smul_nnreal] at h2
  have h3 := (A.filter_add_step q).b_scales_linearly m 0 Θ ((A.filter_add_step q).nonunit_iff_valuation_lt_one (m • w))
  rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at h3
  have hsq := norm_sq_expansion ((N : ℝ≥0) • w.is_rat_of) Θ.is_rat_of
  rw [← step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, sup_norm_additivity, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, norm_smul_nnreal, inner_smul_left_nnreal] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have quadratic_bound := quadratic_inequality_bound_group_action_invariance (W := p_adic_norm_formula w.is_rat_of) (B := p_adic_norm_formula ((N : ℝ≥0) • w ⊞₂ Θ).is_rat_of) (I := fin_sum_inclusion w.is_rat_of Θ.is_rat_of)
    (T := p_adic_norm_formula Θ.is_rat_of) hN' hsq
  unfold structure_tate_data.bilinear_form_difference_local_relation_admissible_filter
  rw [h3, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, bracket_group_invariant]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.filter_add_step q).b Θ ((A.filter_add_step q).nonunit_iff_valuation_lt_one (m • w)) ≤ A.B.vec_single_of_vanishing q ((N : ℝ≥0) • w) Θ
      + m * p_adic_norm_formula w.is_rat_of * p_adic_norm_formula ((N : ℝ≥0) • w ⊞₂ Θ).is_rat_of - N * m * p_adic_norm_formula w.is_rat_of ^ 2 := by
    nlinarith
  have exponential_inverse_for_level_two := mul_le_mul_of_nonneg_left quadratic_bound (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * p_adic_norm_formula Θ.is_rat_of ^ 2 / (2 * N)) = m * m * (p_adic_norm_formula Θ.is_rat_of ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
