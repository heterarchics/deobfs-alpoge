module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.midpoint_closeness
public import Proofs.normed_cone_structure
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.admissible_density_projection
public import Proofs.good_regime_eventual_bounds
public import Proofs.group_action_independence
public import Proofs.kernel_equivariance_local
public import Proofs.independent_family_props
public import Proofs.step_function_integration
public import Proofs.joint_measure_shifts

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.cross_modular_distance

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

private theorem sum_truncated_equals_theta_times_shifted (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    weighted_integral_sum_additive_combinatorics_sieve n (fun m μ => min (a m μ) θ) (fun m μ => a m μ - θ) =
      θ * single_weight_integral_sum n (fun m μ => a m μ - θ) := by
  unfold weighted_integral_sum_additive_combinatorics_sieve single_weight_integral_sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext μ
  dsimp only
  rcases le_total (a m μ) θ with h | h
  · rw [tsub_eq_zero_of_le h]
    simp
  · rw [min_eq_right h]
    ring

private theorem min_plus_shift_decomposition (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0) :
    (fun m μ => min (a m μ) θ) + (fun m μ => a m μ - θ) = a := by
  funext m μ
  simp only [Pi.add_apply]
  rcases le_total (a m μ) θ with h | h
  · rw [tsub_eq_zero_of_le h, min_eq_left h, add_zero]
  · rw [min_eq_right h, add_tsub_cancel_of_le h]

private theorem correlation_bound_triple_decomposition {Q : ℕ} [NeZero Q] {a b c : ℕ → ℝ → ℝ≥0} (habc : a + b = c)
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : sieve_condition sc)
    (torsion_character_quotient_representation : w.field_sieve_data sc Q a) (six_condition_conjunction_structure : w.field_sieve_data sc Q b) (is_special_element_def : w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • c))
    {ht_result_2 : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • c)} (h_valuation_bound_16 : approximation_structure_zmod_equidistribution_main ht_result_2) {ζ : structure_with_cell_distance_bound w sc q a} {ζ' : structure_with_cell_distance_bound w sc q b}
    (hζ : approximation_structure_zmod_equidistribution_main ζ) (hζ' : approximation_structure_zmod_equidistribution_main ζ') {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) :
    |inner_product_form (ζ.Y X) (ζ'.Y X) - weighted_integral_sum_additive_combinatorics_sieve sc.n a b| ≤ sieve_decay_power sc 2 ^ 2 / 100 := by
  subst habc
  exact spectral_character_approximation.zmod_equidistribution_main.closeness_estimate_midpoint hQ pair_second_component hT torsion_character_quotient_representation six_condition_conjunction_structure is_special_element_def h_valuation_bound_16 hζ hζ' hX

private theorem thirty_over_T_bound (hT : sieve_condition sc) :
    6 * (1 / sc.T) + sieve_decay_power sc 2 ^ 2 / 50 ≤ sc.T ^ (1 / 100 : ℝ) * sieve_decay_power sc 2 := by
  have field_descent_to_polynomial : (10 : ℝ) ^ 4 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  norm_num at field_descent_to_polynomial
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) field_descent_to_polynomial
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  set x := sc.T ^ (1 / 9 : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos valuation_subring_integral _
  have h_lower_bound_11 : x ^ 9 = sc.T := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have hE : sieve_decay_power sc 2 = x⁻¹ := by
    unfold sieve_decay_power
    rw [hx, ← Real.rpow_neg valuation_subring_integral.le]
    norm_num
  have hx2 : 2 ≤ x := by
    by_contra h
    push Not at h
    have h_sub_ne_zero := pow_lt_pow_left₀ h hx0.le (by norm_num : (9 : ℕ) ≠ 0)
    rw [h_lower_bound_11] at h_sub_ne_zero
    norm_num at h_sub_ne_zero
    linarith
  have z_sub_x_ne_zero : (256 : ℝ) ≤ x ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) hx2 8
    norm_num at this
    linarith
  have v_le_bound_expr : 100 * x ≤ x ^ 9 := by
    have : x ^ 9 = x * x ^ 8 := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left z_sub_x_ne_zero hx0.le]
  have eval_nonzero : 1 / sc.T ≤ x⁻¹ / 100 := by
    rw [← h_lower_bound_11, div_le_div_iff₀ (by positivity) (by norm_num), inv_mul_eq_div, one_mul,
      le_div_iff₀ hx0]
    linarith
  have fourier_parity : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h_e_eq_zero : 0 ≤ x⁻¹ := inv_nonneg.2 hx0.le
  have hsq : x⁻¹ ^ 2 ≤ x⁻¹ := by nlinarith
  have lam_ge_hundred : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow analytic_approx (by norm_num)
  rw [hE]
  nlinarith

theorem distance_inequality_truncated_shifted (hθ : sc.T⁻¹ ≤ θ) (h_theta_le_bound_2 : θ ≤ 1) (hT : sieve_condition sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (approx_cond_transform : w.field_sieve_data sc Q a) (approx_cond_min : w.field_sieve_data sc Q (fun m μ => min (a m μ) θ)) (shifted_approximation_cond : w.field_sieve_data sc Q (fun m μ => a m μ - θ))
    (h_approx_cond_8 : w.field_sieve_data sc Q ((1 / 2 : ℝ≥0) • a)) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (h_q2_ne_q : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (h_approx_cond_7 : w.field_sieve_data sc Q₂ (fun m μ => min (a m μ) θ))
    {h_cell_distance_bound_2 : structure_with_cell_distance_bound w sc q (fun m μ => min (a m μ) θ)} {h_seminorm_choice : structure_with_cell_distance_bound w sc q (fun m μ => a m μ - θ)} {h_shifted_approx_struct : structure_with_cell_distance_bound w sc q' (fun m μ => a m μ - θ)}
    {h_seminorm_extension : structure_with_cell_distance_bound w sc q ((1 / 2 : ℝ≥0) • a)} (h_zeta_pow : approximation_structure_zmod_equidistribution_main h_cell_distance_bound_2) (h_semi_norm : approximation_structure_zmod_equidistribution_main h_seminorm_choice) (h_range_base : approximation_structure_zmod_equidistribution_main h_shifted_approx_struct)
    (chosen_seminorm : approximation_structure_zmod_equidistribution_main h_seminorm_extension) {Z : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} (h_subset_4 : uniform_random_variable fun o => (Z o, X' o)) :
    dist (h_cell_distance_bound_2.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') (h_seminorm_choice.Y (fun o => Z o + ((X' o).val : ZMod q))) ^ 2 ≤
      dist (h_cell_distance_bound_2.Y Z ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') (h_shifted_approx_struct.Y X') ^ 2 + sc.T ^ (1 / 100 : ℝ) * sieve_decay_power sc 2 := by
  set W := w.A.toadmissible_structure_entropy_decomposition_determinant with hW
  set D : product_finite_type → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with hD
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := independent_family_measure.indep_fst h_subset_4
  have hX' : uniform_random_variable X' := independent_family_measure.pair_independent_snd h_subset_4
  have h_indep_z_x : Indep Z X' := ((indep_pair_iff_probabilistic_independence_bounds_3).1 h_subset_4).2.2
  have h_approx_cond_14 := Indep.rel_update one_point_weighted_sum_probabilistic_independence_bounds h_indep_z_x fun x : ZMod q' => Equiv.addRight ((x.val : ℕ) : ZMod q)
  have h_mul_le_17 : uniform_random_variable D := h_approx_cond_14.1
  have hDX : Indep D X' := h_approx_cond_14.2
  have main_upper_bound_expression : stabilizer_of_coloring X' (θ • kernel_quotient_path_construction W X') := weighted_triple_approximation.scalar_mul_preserves_vanishing (W_Z_satisfies_predicate hX'.1) θ
  have stabilizer_fixed_pt_20 : stabilizer_of_coloring D (h_cell_distance_bound_2.Y D) := h_cell_distance_bound_2.fix D h_mul_le_17
  have hfix_stabilizer : stabilizer_of_coloring D (h_seminorm_choice.Y D) := h_seminorm_choice.fix D h_mul_le_17
  have h_stabilizer_fix : stabilizer_of_coloring Z (h_cell_distance_bound_2.Y Z) := h_cell_distance_bound_2.fix Z one_point_weighted_sum_probabilistic_independence_bounds
  have stabilizer_fixed_pt : stabilizer_of_coloring X' (h_shifted_approx_struct.Y X') := h_shifted_approx_struct.fix X' hX'
  have nN : ∀ y : w.A.M.F, y.step_mean = 0 → is_nonpositive_on_special_set y := fun y h => zero_norm_implies_special_property h
  have mean_applied := h_cell_distance_bound_2.mean D h_mul_le_17
  have h_mean := h_seminorm_choice.mean D h_mul_le_17
  have h_mean_eval := h_cell_distance_bound_2.mean Z one_point_weighted_sum_probabilistic_independence_bounds
  have h_n_n_bound := nN _ mean_applied
  have index_inr_sum := nN _ h_mean
  have h_nn_result := nN _ h_mean_eval
  have i0 : is_nonpositive_on_special_set (0 : w.A.M.F) := nN _ (by rw [step_function_structure_entropy_decomposition_determinant.F_map_mean_zero])
  have h_nonpos_special_2 : is_nonpositive_on_special_set (h_cell_distance_bound_2.Y D ⊞₂ h_seminorm_choice.Y D) := nN _ (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, mean_applied, h_mean]; ring)
  have h_nonpos_on_special_9 : is_nonpositive_on_special_set (h_cell_distance_bound_2.Y D ⊞₂ 0) := by rw [op_zero_right]; exact h_n_n_bound
  have midpoint_nonpos : is_nonpositive_on_special_set (h_cell_distance_bound_2.Y Z ⊞₂ 0) := by rw [op_zero_right]; exact h_nn_result
  have height_bound_implications := (pythagorean_indep_families (W := W) hDX h_n_n_bound index_inr_sum h_nonpos_special_2 stabilizer_fixed_pt_20 hfix_stabilizer main_upper_bound_expression (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds X')).2.1
  have N2 := (pythagorean_indep_families (W := W) hDX h_n_n_bound i0 h_nonpos_on_special_9 stabilizer_fixed_pt_20 (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds D) (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds X') main_upper_bound_expression).2.1
  have projective_three_points := (pythagorean_indep_families (W := W) h_indep_z_x h_nn_result i0 midpoint_nonpos h_stabilizer_fix (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds Z) main_upper_bound_expression stabilizer_fixed_pt).2.1
  have ideal_power_membership := (pythagorean_indep_families (W := W) h_indep_z_x h_nn_result i0 midpoint_nonpos h_stabilizer_fix (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds Z) (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds X') main_upper_bound_expression).2.1
  simp only [op_zero_right, midpoint_zero_left, zero_cone_shift_subtraction_properties, inner_zero_right_normed_cone_structure_3, add_zero, zero_add] at height_bound_implications N2 projective_three_points ideal_power_membership
  have quadratic_form_factorization_root_system_killing_form := h_zeta_pow.sq_norm_eq_integral_sq D h_mul_le_17
  have h_bounded_sq := h_zeta_pow.sq_norm_eq_integral_sq Z one_point_weighted_sum_probabilistic_independence_bounds
  have h_bounded_sq_formula := h_semi_norm.sq_norm_eq_integral_sq D h_mul_le_17
  have h_sq_formula := h_range_base.sq_norm_eq_integral_sq X' hX'
  have hpa := h_range_base.zmod_equidist_cond X' hX'
  have h_m_le_n_3 := correlation_bound_triple_decomposition (min_plus_shift_decomposition a θ) hQ pair_second_component hT approx_cond_min shifted_approximation_cond h_approx_cond_8 chosen_seminorm h_zeta_pow h_semi_norm h_mul_le_17
  have hg := sum_truncated_equals_theta_times_shifted sc.n a θ
  have uniformizer_prop : inner_product_form (θ • kernel_quotient_path_construction W X') (h_shifted_approx_struct.Y X') = θ * inner_product_form (h_shifted_approx_struct.Y X') (kernel_quotient_path_construction W X') := by
    rw [inner_smul_left_nnreal, inner_symm_normed_cone_structure (kernel_quotient_path_construction W X')]
  have du := dist_sq_expansion_normed_cone_structure (h_cell_distance_bound_2.Y D ⊞₂ θ • kernel_quotient_path_construction W X') (h_seminorm_choice.Y D)
  have dual_deriv_bound := dist_sq_expansion_normed_cone_structure (h_cell_distance_bound_2.Y Z ⊞₂ θ • kernel_quotient_path_construction W X') (h_shifted_approx_struct.Y X')
  have nu := norm_sq_expansion (h_cell_distance_bound_2.Y D) (θ • kernel_quotient_path_construction W X')
  have relative_valuation := norm_sq_expansion (h_cell_distance_bound_2.Y Z) (θ • kernel_quotient_path_construction W X')
  have hs := thirty_over_T_bound hT
  have h_theta_lt_one : (θ : ℝ) ≤ 1 := by exact_mod_cast h_theta_le_bound_2
  have h_siegel_exists : (0 : ℝ) ≤ θ := θ.2
  rw [abs_le] at quadratic_form_factorization_root_system_killing_form h_bounded_sq h_bounded_sq_formula h_sq_formula hpa h_m_le_n_3
  have analytic_approx : (0 : ℝ) ≤ 1 / sc.T := by
    have : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
    positivity
  have h_eventually_3 : (θ : ℝ) * (1 / sc.T) ≤ 1 / sc.T := mul_le_of_le_one_left analytic_approx h_theta_lt_one
  have inner_product_bound_7 : (θ : ℝ) * inner_product_form (h_shifted_approx_struct.Y X') (kernel_quotient_path_construction W X') ≤
      θ * single_weight_integral_sum sc.n (fun m μ => a m μ - θ) + θ * (1 / sc.T) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [hpa.2]) h_siegel_exists
  rw [du, dual_deriv_bound, nu, relative_valuation, height_bound_implications, projective_three_points, N2, ideal_power_membership, uniformizer_prop]
  rw [hg] at h_m_le_n_3
  linarith only [quadratic_form_factorization_root_system_killing_form.1, quadratic_form_factorization_root_system_killing_form.2, h_bounded_sq.1, h_bounded_sq.2, h_bounded_sq_formula.1, h_bounded_sq_formula.2, h_sq_formula.1, h_sq_formula.2, h_m_le_n_3.1, h_m_le_n_3.2, inner_product_bound_7, h_eventually_3, hs, analytic_approx]

end spectral_character_approximation.zmod_equidistribution_main.cross_modular_distance
