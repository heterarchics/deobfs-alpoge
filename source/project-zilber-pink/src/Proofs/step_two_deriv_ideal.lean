import Proofs.bilinear_form_invariance
import Proofs.pi_map_submodule_rank
import Proofs.step_function_discretization

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.global_zeta_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 normed_smul_metric_space

theorem sup_norm_additivity {L : Type*} [valued_complete_lattice L] (u v : step_function_structure_entropy_decomposition_determinant L) : u.is_rat_of ⊞₂ v.is_rat_of = (u ⊞₂ v).is_rat_of := by
  rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, normed_smul_metric_space.op_commutativity, step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, normed_smul_metric_space.op_commutativity,
    step_function_structure_entropy_decomposition_determinant.step_add_compose, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, neg_add_rev]

theorem quadratic_inequality_bound_group_action_invariance {W B I T N : ℝ} (hN : 0 < N) (h : B ^ 2 = (N * W) ^ 2 + T ^ 2 + 2 * (N * I)) :
    W * B ≤ N * W ^ 2 + I + T ^ 2 / (2 * N) := by
  have key : N * (W * B) ≤ N * (N * W ^ 2 + I + T ^ 2 / (2 * N)) := by
    have e : N * (T ^ 2 / (2 * N)) = T ^ 2 / 2 := by field_simp
    rw [mul_add, mul_add, e]
    nlinarith [sq_nonneg (N * W - B)]
  exact le_of_mul_le_mul_left key hN

theorem deriv_ideal_of_power_series_well_defined : scaled_convexity_bound := by
  intro A d q w Θ R N m twist_map h_mono_product hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.pl q).atom_2 ((A.pl q).nonunit_iff_valuation_lt_one (m • w)) = 0 := ((A.pl q).g_lipschitz_and_bilinear_bound (m • w) (m • w)).2.1
  have complement_wrt_subalgebra_sup : step_function_is_staircase ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := bounded_at_one_iff.2 (by simpa using hw.smul N)
  have mΘ : step_function_is_staircase Θ 1 ((N * R : ℕ) : ℝ) :=
    (bounded_at_one_iff.2 hΘ).monotone_in_R_step_function_discretization (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := d.bilinear_form_subadditivity_height_and_prime_bounds one_pos (twist_map.smul _) h_mono_product complement_wrt_subalgebra_sup mΘ q _ hvol
  have h1 := ((A.pl q).inner_product_and_distance_inequality ((N : ℝ≥0) • w) (m • w)).1
  rw [step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, bracket_group_invariant, norm_sq_eq_sq_norm] at h1
  have h2 := (abs_le.1 ((A.pl q).bilinear_form_bounded_by_norm_times_distance ((N : ℝ≥0) • w ⊞₂ Θ) ((A.pl q).nonunit_iff_valuation_lt_one (m • w)))).2
  rw [(A.pl q).dist_projection_to_origin_eq_norm, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, norm_smul_nnreal] at h2
  have h3 := (A.pl q).b_scales_linearly m 0 Θ ((A.pl q).nonunit_iff_valuation_lt_one (m • w))
  rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at h3
  have hsq := norm_sq_expansion ((N : ℝ≥0) • w.is_rat_of) Θ.is_rat_of
  rw [← step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, sup_norm_additivity, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, norm_smul_nnreal, inner_smul_left_nnreal] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have quadratic_bound := quadratic_inequality_bound_group_action_invariance (W := p_adic_norm_formula w.is_rat_of) (B := p_adic_norm_formula ((N : ℝ≥0) • w ⊞₂ Θ).is_rat_of) (I := fin_sum_inclusion w.is_rat_of Θ.is_rat_of)
    (T := p_adic_norm_formula Θ.is_rat_of) hN' hsq
  unfold to_lex_ordering
  rw [h3, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps, bracket_group_invariant]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.pl q).b Θ ((A.pl q).nonunit_iff_valuation_lt_one (m • w)) ≤ A.vec_single_of_vanishing q ((N : ℝ≥0) • w) Θ
      + m * p_adic_norm_formula w.is_rat_of * p_adic_norm_formula ((N : ℝ≥0) • w ⊞₂ Θ).is_rat_of - N * m * p_adic_norm_formula w.is_rat_of ^ 2 := by
    nlinarith
  have exponential_inverse_for_level_two := mul_le_mul_of_nonneg_left quadratic_bound (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * p_adic_norm_formula Θ.is_rat_of ^ 2 / (2 * N)) = m * m * (p_adic_norm_formula Θ.is_rat_of ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end bounded_height_framework.E.global_zeta_properties
