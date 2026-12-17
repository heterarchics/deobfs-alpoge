module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.bracket_norm_bounds
public import Proofs.weighted_integral_cone
public import Proofs.convex_sum_pairing_bounds
public import Proofs.entropy_sqrt_inequalities
public import Proofs.equidistribution_density
public import Proofs.inner_product_boxplus_ops
public import Proofs.group_action_independence
public import Proofs.good_regime_eventual_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.metric_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}


theorem associativity_dist_bound (f g Θ : w.A.M.F) :
    dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 2 * (inner_product_form f (g ⊞₂ Θ) - inner_product_form f g - inner_product_form f Θ) := by
  have h1 := norm_sq_expansion (f ⊞₂ g) Θ
  have h2 := norm_sq_expansion f (g ⊞₂ Θ)
  have h3 := norm_sq_expansion f g
  have h4 := norm_sq_expansion g Θ
  have hd := dist_sq_expansion_normed_cone_structure ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ))
  have i_two_ge_one := additive_pairing ((f ⊞₂ g) ⊞₂ Θ) f (g ⊞₂ Θ)
  have alpha_plus_three_le_two_pow_i_two := additive_pairing f (f ⊞₂ g) Θ
  have index_type_d_lower_bound_one := inner_product_identities.inner_op_left f g
  have k_times_index_type_d_bounded_by := additive_pairing (g ⊞₂ Θ) (f ⊞₂ g) Θ
  have choice_cubic_bound := additive_pairing (f ⊞₂ g) g Θ
  have divides_power_of_two := inner_product_identities.inner_op_left g f
  have k_times_bounded_by_power_of_two := inner_product_identities.inner_op_left Θ g
  rw [op_commutativity g f] at divides_power_of_two
  rw [op_commutativity Θ g] at k_times_bounded_by_power_of_two
  have c1 := inner_symm_normed_cone_structure ((f ⊞₂ g) ⊞₂ Θ) f
  have c2 := inner_symm_normed_cone_structure ((f ⊞₂ g) ⊞₂ Θ) (g ⊞₂ Θ)
  have matrix_divisibility_implies_subspace_preservation := inner_symm_normed_cone_structure (g ⊞₂ Θ) (f ⊞₂ g)
  have four_element_fin_vector := inner_symm_normed_cone_structure (f ⊞₂ g) g
  have linear_bound_coefficient := inner_symm_normed_cone_structure (g ⊞₂ Θ) Θ
  have main_result_9 := inner_symm_normed_cone_structure g f
  have main_classification_result := inner_symm_normed_cone_structure Θ g
  nlinarith

theorem dist_zero_eq_norm_metric_approximation_bounds (y : w.A.M.F) : dist 0 y = norm_from_origin y := by
  have h := dist_op_right (0 : w.A.M.F) y
  rwa [midpoint_zero_left] at h

theorem norm_le_norm_add_dist (y y' : w.A.M.F) : norm_from_origin y ≤ norm_from_origin y' + dist y y' := by
  have h := dist_triangle (0 : w.A.M.F) y' y
  rw [dist_zero_eq_norm_metric_approximation_bounds, dist_zero_eq_norm_metric_approximation_bounds, dist_comm y' y] at h
  exact h

theorem dist_lipschitz_bound (x y y' : w.A.M.F) :
    inner_product_form x y - inner_product_form x y' ≤ dist y y' * (2 * norm_from_origin x + norm_from_origin y + norm_from_origin y') := by
  have e1 := dist_sq_expansion_normed_cone_structure x y
  have e2 := dist_sq_expansion_normed_cone_structure x y'
  have t1 : dist x y ≤ norm_from_origin x + norm_from_origin y := by
    have := dist_triangle x 0 y
    rwa [dist_comm x 0, dist_zero_eq_norm_metric_approximation_bounds, dist_zero_eq_norm_metric_approximation_bounds] at this
  have t2 : dist x y' ≤ dist x y + dist y y' := dist_triangle x y y'
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : dist x y ≤ dist x y' + dist y y' := by
    have := dist_triangle x y' y
    rwa [dist_comm y' y] at this
  have n1 := norm_le_norm_add_dist y y'
  have composite_ceil := norm_le_norm_add_dist y' y
  rw [dist_comm y' y] at composite_ceil
  have moller_character_formula := dist_nonneg (x := x) (y := y)
  have moller_column_decomposition := dist_nonneg (x := x) (y := y')
  have modular_difference_expression_derivative := dist_nonneg (x := y) (y := y')
  have quadratic_form_real_part_nonnegativity := norm_nonneg_normed_cone_structure_3 x
  have hn1 := norm_nonneg_normed_cone_structure_3 y
  have hn2 := norm_nonneg_normed_cone_structure_3 y'
  have nz_witness : dist x y' ≤ norm_from_origin x + norm_from_origin y' := by
    have := dist_triangle x 0 y'
    rwa [dist_comm x 0, dist_zero_eq_norm_metric_approximation_bounds, dist_zero_eq_norm_metric_approximation_bounds] at this
  have key : 2 * (inner_product_form x y - inner_product_form x y') = (norm_from_origin y ^ 2 - norm_from_origin y' ^ 2) + (dist x y' ^ 2 - dist x y ^ 2) := by
    linarith
  have ceiling_quotient_formula : norm_from_origin y ^ 2 - norm_from_origin y' ^ 2 ≤ dist y y' * (norm_from_origin y + norm_from_origin y') := by
    nlinarith [mul_le_mul_of_nonneg_right n1 (add_nonneg hn1 hn2)]
  have degree_formula_local_embedding_approximation : dist x y' ^ 2 - dist x y ^ 2 ≤ dist y y' * (dist x y' + dist x y) := by
    nlinarith [mul_le_mul_of_nonneg_right t2 (add_nonneg moller_column_decomposition moller_character_formula)]
  have unit_shift_lemma : dist y y' * (dist x y' + dist x y) ≤ dist y y' * (2 * norm_from_origin x + norm_from_origin y + norm_from_origin y') :=
    mul_le_mul_of_nonneg_left (by linarith) modular_difference_expression_derivative
  nlinarith [mul_nonneg modular_difference_expression_derivative quadratic_form_real_part_nonnegativity, mul_nonneg modular_difference_expression_derivative hn1, mul_nonneg modular_difference_expression_derivative hn2]

theorem dense_map_preserves_approx {Γ Δ : Type} {Y : product_finite_type → Γ} {Z : product_finite_type → Δ} (h : measurable_wrt Y Z) {y : w.A.M.F} (hy : stabilizer_of_coloring Y y) :
    stabilizer_of_coloring Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)


theorem sieve_error_term_bounds (T : ℝ) (hT : (10 : ℝ) ^ 5000 ≤ T) :
    14 / T + √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) ≤
      T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le one_pos analytic_approx
  have h_t_sq_le_t_cube : (32 : ℝ) ^ 8 ≤ T :=
    calc (32 : ℝ) ^ 8 ≤ 10 ^ 13 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ T := hT
  clear hT
  set p := T ^ (-(1 / 8 : ℝ)) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos valuation_subring_integral _
  have h_p_ge_eight : p ^ 8 = 1 / T := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
    rw [Real.rpow_neg_one]
  have h_mul_le_26 : 1 / √T = p ^ 4 := by
    have h1 : √(1 / T) = p ^ 4 := by
      rw [← h_p_ge_eight, show p ^ 8 = (p ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [← h1, Real.sqrt_div' 1 valuation_subring_integral.le, Real.sqrt_one]
  have t_positive : 0 < √T := Real.sqrt_pos.2 valuation_subring_integral
  have h_indep_family_2 : √T * √T = T := Real.mul_self_sqrt valuation_subring_integral.le
  have h_ramsey_bound : 1 / T * √(2 * T) = √2 * p ^ 4 := by
    rw [Real.sqrt_mul (by norm_num) T, ← h_mul_le_26]
    field_simp
    nlinarith [h_indep_family_2]
  have h_j_bound_2 : p ≤ 1 / 32 := by
    have h32 : ((1 : ℝ) / 32) ^ 8 = 1 / 32 ^ 8 := by norm_num
    have hle : p ^ 8 ≤ (1 / 32) ^ 8 := by
      rw [h_p_ge_eight, h32]
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      exact h_t_sq_le_t_cube
    exact (pow_le_pow_iff_left₀ hp0.le (by norm_num) (by norm_num)).1 hle
  have hp1 : p ≤ 1 := by linarith
  have pfaffian_as_determinant_of_submatrix : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have nonneg_eight_m0 : p ^ 4 ≤ p ^ 2 := pow_le_pow_of_le_one hp0.le hp1 (by norm_num)
  have h_pow_le_pow_16 : p ^ 8 ≤ p ^ 4 := pow_le_pow_of_le_one hp0.le hp1 (by norm_num)
  have hinner : 2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T) ≤ (18 * p ^ 2) ^ 2 := by
    have e1 : 2 / T = 2 * p ^ 8 := by rw [h_p_ge_eight]; ring
    have e2 : 1 / T * (6 * √(2 * T) + 1 / T) = 6 * (1 / T * √(2 * T)) + (1 / T) ^ 2 := by ring
    have eval_rename_sum_inr_eq_aeval_map : 36 / √T = 36 * (1 / √T) := by ring
    have bounded_rational_projection_from_linear_map : (1 / T) ^ 2 = (p ^ 8) ^ 2 := by rw [h_p_ge_eight]
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, h_ramsey_bound, bounded_rational_projection_from_linear_map, h_mul_le_26]
    nlinarith [pow_pos hp0 4, pow_pos hp0 8, pow_pos hp0 2, Real.sqrt_nonneg 2]
  have hr : √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) ≤ 18 * p ^ 2 := by
    calc _ ≤ √((18 * p ^ 2) ^ 2) := Real.sqrt_le_sqrt hinner
      _ = 18 * p ^ 2 := Real.sqrt_sq (by positivity)
  have one_minus_s_sq : 14 / T = 14 * p ^ 8 := by rw [h_p_ge_eight]; ring
  have hpe : p ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hp2 : p ^ 2 ≤ p / 32 := by nlinarith
  nlinarith [pow_pos hp0 8]


theorem main_inequality_with_delta (T : ℝ) (hT : (10 : ℝ) ^ 5000 ≤ T) {δ : ℝ} (hδ : δ ≤ 6 / T) :
    2 / T + 2 * δ + √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + δ * (6 * √T))) ≤
      T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have hfin := sieve_error_term_bounds T hT
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  clear hT
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le one_pos analytic_approx
  have h_mul_le_26 : √T * √T = T := Real.mul_self_sqrt valuation_subring_integral.le
  have t_positive : 0 < √T := Real.sqrt_pos.2 valuation_subring_integral
  have h_inv_pow_eq : 6 / T * (6 * √T) = 36 / √T := by
    rw [div_mul_eq_mul_div, div_eq_div_iff valuation_subring_integral.ne' t_positive.ne']
    linear_combination 36 * h_mul_le_26
  have hm : δ * (6 * √T) ≤ 36 / √T := by
    rw [← h_inv_pow_eq]
    exact mul_le_mul_of_nonneg_right hδ (by positivity)
  have hs : √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + δ * (6 * √T))) ≤
      √(2 * (2 * ((2 / T + 1 / T * (6 * √(2 * T) + 1 / T)) / 2) + 36 / √T)) :=
    Real.sqrt_le_sqrt (by linarith)
  have one_minus_s_sq : 2 / T + 2 * δ ≤ 14 / T := by
    rw [show 14 / T = 2 / T + 2 * (6 / T) by ring]
    linarith
  linarith

theorem scheme_parameter_bounds {sc : sieve_parameter_context} {Q : ℕ} (hT : sieve_condition sc) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) :
    (100 : ℝ) ≤ sc.T ∧ 100 * sc.e * sc.T ≤ 1 / sc.T ∧ Real.log Q ≤ sc.T / 2 := by
  obtain ⟨obtain_hyp, -, h_ramification_tower⟩ := hT
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) obtain_hyp
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T :=
    calc (100 : ℝ) ≤ 10 ^ 5000 := by
          calc (100 : ℝ) = 10 ^ 2 := by norm_num
            _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ sc.T := obtain_hyp
  clear obtain_hyp
  refine ⟨h_sc_lower_bound, ?_, ?_⟩
  · have h_pow_le_pow_48 : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
      rw [Real.rpow_neg valuation_subring_integral.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h_pow_le_pow_48] at h_ramification_tower
    have h_pow_lower_bound : (100 : ℝ) ≤ sc.T ^ 18 := le_trans h_sc_lower_bound (le_self_pow₀ analytic_approx (by norm_num))
    have hp_lower_bound : (0 : ℝ) < sc.T ^ 20 := by positivity
    have hmul : sc.e * sc.T ^ 20 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h_ramification_tower hp_lower_bound.le
      rwa [inv_mul_cancel₀ hp_lower_bound.ne'] at this
    rw [le_div_iff₀ valuation_subring_integral]
    have : sc.T ^ 20 = sc.T ^ 18 * sc.T ^ 2 := by ring
    nlinarith [sc.chain_edge_lengths_positive, pow_pos valuation_subring_integral 2, pow_pos valuation_subring_integral 18]
  · have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have hs := Real.mul_self_sqrt valuation_subring_integral.le
    have pfaffian_as_determinant_of_submatrix : (2 : ℝ) ≤ √sc.T := by
      rw [Real.le_sqrt (by norm_num) valuation_subring_integral.le]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right pfaffian_as_determinant_of_submatrix (Real.sqrt_nonneg sc.T)]

end spectral_character_approximation.zmod_equidistribution_main.metric_approximation_bounds
