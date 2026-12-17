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
public import Proofs.metric_approximation_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.metric_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q Q : ℕ} [NeZero q] [NeZero Q] {a : ℕ → ℝ → ℝ≥0}

theorem core_construction {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {q' : ℕ} [NeZero q'] {δ : ℝ}
    (h_sc_lower_bound : (100 : ℝ) ≤ sc.T) (he : 100 * sc.e * sc.T ≤ 1 / sc.T) (h_scheme_bound : Real.log Q ≤ sc.T / 2)
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q)
    (nonvanishing_log_representation : Real.log (Fintype.card (ZMod Q × Γ)) ≤ sc.T)
    (J : w.field_sieve_data sc Q a) {ζ : structure_with_cell_distance_bound w sc q a} {ζ' : structure_with_cell_distance_bound w sc q' a} (hζ : approximation_structure_zmod_equidistribution_main ζ) (hζ' : approximation_structure_zmod_equidistribution_main ζ')
    {P : product_finite_type → Γ} {X : product_finite_type → ZMod q} {X' : product_finite_type → ZMod q'} {B₁ B' : product_finite_type → ZMod Q}
    (h_b_eq_div : uniform_random_variable (shifted_pair P X')) (h_x_le_u : uniform_random_variable X) (h_analytic_at_2 : measurable_wrt X (shifted_pair P X'))
    (proper_action_3 : uniform_random_variable B₁) (h_indep_48 : Indep B₁ (shifted_pair P X')) (analytic_action_2 : uniform_random_variable B') (h_coeff_val_bound : Indep B' (shifted_pair P X'))
    (hU : shift_label B₁ (lift_vec_to_O X) = shift_label B' (lift_vec_to_O X'))
    (hδ : dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₁ ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant P)
      (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B' ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant P) ≤ δ) :
    dist (ζ.Y X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant P) (ζ'.Y X' ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant P) ≤
      2 / sc.T + 2 * δ +
        √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) := by
  classical
  set W := w.A.toadmissible_structure_entropy_decomposition_determinant with hW
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_delta_nonneg_3 : 0 ≤ δ := le_trans dist_nonneg hδ
  have hP : uniform_random_variable P := independent_family_measure.indep_fst h_b_eq_div
  have hX' : uniform_random_variable X' := independent_family_measure.pair_independent_snd h_b_eq_div
  have h_indep_57 : Indep P X' := ((indep_pair_iff_probabilistic_independence_bounds_3).1 h_b_eq_div).2.2
  have proper_analytic_data_2 : uniform_random_variable fun o => (B₁ o, X o) :=
    (indep_pair_iff_probabilistic_independence_bounds_3).2 ⟨proper_action_3, h_x_le_u, Indep.mono h_indep_48 (independent_family_measure.indep_self _) h_analytic_at_2⟩
  have proper_analytic_data_3 : uniform_random_variable fun o => (B' o, X' o) :=
    (indep_pair_iff_probabilistic_independence_bounds_3).2 ⟨analytic_action_2, hX', Indep.mono h_coeff_val_bound (independent_family_measure.indep_self _) (independent_family_measure.indep_right P X')⟩
  have h1 := ζ.cell Q hQ h_scheme_bound J B₁ X proper_analytic_data_2
  have h2 := ζ'.cell Q hQ' h_scheme_bound J B' X' proper_analytic_data_3
  rw [hU] at h1
  set U : product_finite_type → ZMod Q := shift_label B' (lift_vec_to_O X') with h_set_def
  have h_measurable_15 : measurable_wrt U (shifted_pair B' X') := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [U, shift_label, lift_vec_to_O, h1, h2]
  have h_indep_pair_26 : Indep B' X' := ((indep_pair_iff_probabilistic_independence_bounds_3).1 proper_analytic_data_3).2.2
  have u_le_u_sq : uniform_random_variable U :=
    (Indep.rel_update analytic_action_2 h_indep_pair_26 fun x : ZMod q' => Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have h_poly_cond : Indep (shifted_pair B' X') P := by
    have h0 : Indep B' (shifted_pair X' P) := Indep.mono h_coeff_val_bound (independent_family_measure.indep_self _) (by
      intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      simp only [shifted_pair, h1, h2])
    exact (Indep.associativity_x h0 h_indep_57.symm).1
  have card_u_le_card_z : Indep U P := Indep.mono h_poly_cond h_measurable_15 (independent_family_measure.indep_self _)
  have h_indep_11 : Indep B₁ P := Indep.mono h_indep_48 (independent_family_measure.indep_self _) (independent_family_measure.indep_left P X')
  have h_indep_59 : Indep B' P := Indep.mono h_coeff_val_bound (independent_family_measure.indep_self _) (independent_family_measure.indep_left P X')
  have h_indep_mono : Indep X B₁ := Indep.mono h_indep_48.symm h_analytic_at_2 (independent_family_measure.indep_self _)
  have h_indep_54 : Indep X' B' := h_indep_pair_26.symm
  have stabilizer_fixed_pt_9 : stabilizer_of_coloring (shifted_pair P X') (ζ.Y X) := dense_map_preserves_approx h_analytic_at_2 (ζ.fix X h_x_le_u)
  have polynomial_expression_quadratic_form_packing_bounds : stabilizer_of_coloring P (kernel_quotient_path_construction W P) := W_Z_satisfies_predicate hP.1
  have stabilizer_fixed_pt_13 : stabilizer_of_coloring (shifted_pair P X') (kernel_quotient_path_construction W P) := dense_map_preserves_approx (independent_family_measure.indep_left P X') polynomial_expression_quadratic_form_packing_bounds
  have h_stabilizer_dense : stabilizer_of_coloring (shifted_pair P X') (ζ'.Y X') := dense_map_preserves_approx (independent_family_measure.indep_right P X') (ζ'.fix X' hX')
  have h_measurable_shifted_pair_2 : stabilizer_of_coloring B₁ (kernel_quotient_path_construction W B₁) := W_Z_satisfies_predicate proper_action_3.1
  have measurable_shifted_4 : stabilizer_of_coloring B' (kernel_quotient_path_construction W B') := W_Z_satisfies_predicate analytic_action_2.1
  have h_stabilizer_40 : stabilizer_of_coloring (shifted_pair B' X') (J.Y U) := dense_map_preserves_approx h_measurable_15 (J.fix U u_le_u_sq)
  have h_stabilizer_dense_2 : stabilizer_of_coloring (shifted_pair B' X') (kernel_quotient_path_construction W B') := dense_map_preserves_approx (independent_family_measure.indep_left B' X') measurable_shifted_4
  have h_zeta_ne_zero : (ζ.Y X).step_mean = 0 := ζ.mean X h_x_le_u
  have h_step_mean_zero_16 : (ζ'.Y X').step_mean = 0 := ζ'.mean X' hX'
  have h_aux_6 : (J.Y U).step_mean = 0 := J.mean U u_le_u_sq
  have mZ : (kernel_quotient_path_construction W P).step_mean = 0 := tow_mean_of_local_zero P hP.1
  have h_step_mean_zero_10 : (kernel_quotient_path_construction W B').step_mean = 0 := tow_mean_of_local_zero B' analytic_action_2.1
  have nN : ∀ y : w.A.M.F, y.step_mean = 0 → is_nonpositive_on_special_set y := fun y h => zero_norm_implies_special_property h
  have step_mean_additivity : ∀ x y : w.A.M.F, (x ⊞₂ y).step_mean = x.step_mean + y.step_mean := fun x y => step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v x y
  have h_nn_apply := nN _ h_zeta_ne_zero
  have h_nn_apply_2 := nN _ h_step_mean_zero_16
  have insert_erase_image := nN _ h_aux_6
  have iZ := nN _ mZ
  have iB' := nN _ h_step_mean_zero_10
  have i_two_ge_one : is_nonpositive_on_special_set (ζ.Y X ⊞₂ kernel_quotient_path_construction W P) := nN _ (by rw [step_mean_additivity, h_zeta_ne_zero, mZ]; ring)
  have alpha_plus_three_le_two_pow_i_two : is_nonpositive_on_special_set (ζ'.Y X' ⊞₂ kernel_quotient_path_construction W P) := nN _ (by rw [step_mean_additivity, h_step_mean_zero_16, mZ]; ring)
  have y2_lower_bound_by_one : is_nonpositive_on_special_set ((ζ.Y X ⊞₂ kernel_quotient_path_construction W P) ⊞₂ (ζ'.Y X' ⊞₂ kernel_quotient_path_construction W P)) :=
    nN _ (by rw [step_mean_additivity, step_mean_additivity, step_mean_additivity, h_zeta_ne_zero, h_step_mean_zero_16, mZ]; ring)
  have h_nonpos_on_special_7 : is_nonpositive_on_special_set (J.Y U ⊞₂ kernel_quotient_path_construction W B') := nN _ (by rw [step_mean_additivity, h_aux_6, h_step_mean_zero_10]; ring)
  have nonpos_special_set : is_nonpositive_on_special_set (J.Y U ⊞₂ 0) := by rw [op_zero_right]; exact insert_erase_image
  have i0 : is_nonpositive_on_special_set (0 : w.A.M.F) := nN _ (by rw [step_function_structure_entropy_decomposition_determinant.F_map_mean_zero])
  have h_indep_pair_16 : Indep (shifted_pair P X') B₁ := h_indep_48.symm
  have sum_height_bound : Indep (shifted_pair P X') B' := h_coeff_val_bound.symm
  have height_bound_implications := pythagorean_indep_families (W := W) h_indep_pair_16 i_two_ge_one alpha_plus_three_le_two_pow_i_two y2_lower_bound_by_one (weighted_triple_approximation.indep_add_mem stabilizer_fixed_pt_9 stabilizer_fixed_pt_13) (weighted_triple_approximation.indep_add_mem h_stabilizer_dense stabilizer_fixed_pt_13) h_measurable_shifted_pair_2 h_measurable_shifted_pair_2
  have N2 := (pythagorean_indep_families (W := W) h_indep_pair_16 h_nn_apply iZ i_two_ge_one stabilizer_fixed_pt_9 stabilizer_fixed_pt_13 h_measurable_shifted_pair_2 (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds B₁)).2.2
  have projective_three_points := pythagorean_indep_families (W := W) h_poly_cond insert_erase_image iB' h_nonpos_on_special_7 h_stabilizer_40 h_stabilizer_dense_2 (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds P) polynomial_expression_quadratic_form_packing_bounds
  have ideal_power_membership := (pythagorean_indep_families (W := W) sum_height_bound h_nn_apply_2 iZ alpha_plus_three_le_two_pow_i_two h_stabilizer_dense stabilizer_fixed_pt_13 measurable_shifted_4 (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds B')).2.2
  have prime_ideal_divisibility_tools := (pythagorean_indep_families (W := W) sum_height_bound h_nn_apply_2 iZ alpha_plus_three_le_two_pow_i_two h_stabilizer_dense stabilizer_fixed_pt_13 (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds B') measurable_shifted_4).2.2
  have ideal_map_homogeneous_saturation := (pythagorean_indep_families (W := W) h_indep_pair_16 h_nn_apply_2 iZ alpha_plus_three_le_two_pow_i_two h_stabilizer_dense stabilizer_fixed_pt_13 (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds B₁) h_measurable_shifted_pair_2).2.2
  have field_extension_ideal_transfer := (pythagorean_indep_families (W := W) card_u_le_card_z insert_erase_image i0 nonpos_special_set (J.fix U u_le_u_sq) (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds U) (filtration_data_field_galois_approximation.holds_for_zero_good_regime_eventual_bounds P) polynomial_expression_quadratic_form_packing_bounds).2.1
  simp only [op_zero_right, midpoint_zero_left] at N2 projective_three_points ideal_power_membership prime_ideal_divisibility_tools ideal_map_homogeneous_saturation field_extension_ideal_transfer
  rw [dist_self] at height_bound_implications
  have h_commutator_shift : inner_product_form (J.Y U) (kernel_quotient_path_construction W P) = 0 := by rw [field_extension_ideal_transfer, zero_cone_shift_subtraction_properties, inner_zero_right_normed_cone_structure_3]; ring
  have theta_transform_law : inner_product_form (J.Y U) (kernel_quotient_path_construction W B' ⊞₂ kernel_quotient_path_construction W P) = inner_product_form (J.Y U) (kernel_quotient_path_construction W B') := by
    rw [projective_three_points.2.1, zero_cone_shift_subtraction_properties]; ring
  have h_j_le_pow_n := J.squared_norm_approx_error_bound w u_le_u_sq
  have h_j_le_integral := J.ball_bounds w u_le_u_sq
  have zeta_norm_one := hζ.sq_norm_eq_integral_sq X h_x_le_u
  have h_bounded_square := hζ'.sq_norm_eq_integral_sq X' hX'
  have h_mem_subring : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_sc_lower_bound
  have h_sqrt_bound_22 : 2 * √sc.T ≤ 2 * √(2 * sc.T) := by gcongr; linarith
  have h_norm_sq_bound_9 : (2 * √(2 * sc.T)) ^ 2 = 8 * sc.T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hJ2 : norm_from_origin (J.Y U) ^ 2 ≤ 4 * sc.T := by
    have := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) h_j_le_integral 2
    rw [mul_pow, Real.sq_sqrt valuation_subring_integral.le] at this
    linarith
  have disjoint_not_mem : norm_from_origin (J.Y U) ≤ 2 * √(2 * sc.T) := h_j_le_integral.trans h_sqrt_bound_22
  have n_inv_s_le_one : norm_from_origin (ζ.Y X) ≤ 2 * √(2 * sc.T) := by
    have : norm_from_origin (ζ.Y X) ^ 2 ≤ (2 * √(2 * sc.T)) ^ 2 := by
      rw [h_norm_sq_bound_9]
      have a1 := abs_le.1 h_j_le_pow_n
      have a2 := abs_le.1 zeta_norm_one
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (by positivity) two_ne_zero).1 this
  have h_norm_bound_2 : norm_from_origin (ζ'.Y X') ≤ 2 * √(2 * sc.T) := by
    have : norm_from_origin (ζ'.Y X') ^ 2 ≤ (2 * √(2 * sc.T)) ^ 2 := by
      rw [h_norm_sq_bound_9]
      have a1 := abs_le.1 h_j_le_pow_n
      have a2 := abs_le.1 h_bounded_square
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (by positivity) two_ne_zero).1 this
  have hn1 : |norm_from_origin (J.Y U) ^ 2 - norm_from_origin (ζ.Y X) ^ 2| ≤ 2 / sc.T := by
    have a1 := abs_le.1 h_j_le_pow_n
    have a2 := abs_le.1 zeta_norm_one
    have h_ramsey_bound : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, h_ramsey_bound]
    constructor <;> linarith
  have hn2 : |norm_from_origin (J.Y U) ^ 2 - norm_from_origin (ζ'.Y X') ^ 2| ≤ 2 / sc.T := by
    have a1 := abs_le.1 h_j_le_pow_n
    have a2 := abs_le.1 h_bounded_square
    have h_ramsey_bound : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, h_ramsey_bound]
    constructor <;> linarith
  have h_quotient_eq : ∀ V : product_finite_type → ZMod Q, Loc V → H V ≤ 2 * sc.T := fun V hV =>
    (entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties.entropy_bound_local hV).trans (by rw [ZMod.card]; linarith)
  have geometric_fiber_pullbacks := spectral_character_approximation.jacobian_chart_compatibility_lifting.inner_product_bound_via_norm_difference W proper_action_3.1 h_x_le_u.1 h_indep_mono h_aux_6 h_zeta_ne_zero h_nn_apply (ζ.fix X h_x_le_u) (h_quotient_eq B₁ proper_action_3.1) disjoint_not_mem n_inv_s_le_one h1 hn1
  have galois_root_adjoin := spectral_character_approximation.jacobian_chart_compatibility_lifting.inner_product_bound_via_norm_difference W analytic_action_2.1 hX'.1 h_indep_54 h_aux_6 h_step_mean_zero_16 h_nn_apply_2 (ζ'.fix X' hX') (h_quotient_eq B' analytic_action_2.1) disjoint_not_mem h_norm_bound_2
    h2 hn2
  have gauss_additivity_left := (indep_pair_map_add_and_orthogonal (W := W) h_indep_11).1
  have h_indep_gauss := (indep_pair_map_add_and_orthogonal (W := W) h_indep_59).1
  have h_analytic_6 : uniform_random_variable (shifted_pair B' P) := (indep_pair_iff_probabilistic_independence_bounds_3).2 ⟨analytic_action_2, hP, h_indep_59⟩
  have proper_analytic_action_17 : uniform_random_variable (shifted_pair B₁ P) := (indep_pair_iff_probabilistic_independence_bounds_3).2 ⟨proper_action_3, hP, h_indep_11⟩
  have h_power_ineq_6 : ∀ V : product_finite_type → ZMod Q, Loc (shifted_pair V P) → norm_from_origin (kernel_quotient_path_construction W (shifted_pair V P)) ≤ √sc.T := by
    intro V hV
    rw [Real.le_sqrt (norm_nonneg_normed_cone_structure_3 _) valuation_subring_integral.le, norm_sq_W_eq_H hV]
    exact (entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties.entropy_bound_local hV).trans nonvanishing_log_representation
  have norm_from_origin_bound_2 : norm_from_origin (kernel_quotient_path_construction W B₁ ⊞₂ kernel_quotient_path_construction W P) ≤ √sc.T := by rw [← gauss_additivity_left]; exact h_power_ineq_6 B₁ proper_analytic_action_17.1
  have hm_root : norm_from_origin (kernel_quotient_path_construction W B' ⊞₂ kernel_quotient_path_construction W P) ≤ √sc.T := by rw [← h_indep_gauss]; exact h_power_ineq_6 B' h_analytic_6.1
  have difference_bound := dist_lipschitz_bound (J.Y U) (kernel_quotient_path_construction W B₁ ⊞₂ kernel_quotient_path_construction W P) (kernel_quotient_path_construction W B' ⊞₂ kernel_quotient_path_construction W P)
  have hΔ : inner_product_form (J.Y U) (kernel_quotient_path_construction W B₁ ⊞₂ kernel_quotient_path_construction W P) - inner_product_form (J.Y U) (kernel_quotient_path_construction W B' ⊞₂ kernel_quotient_path_construction W P) ≤ δ * (6 * √sc.T) := by
    have hfac : 2 * norm_from_origin (J.Y U) + norm_from_origin (kernel_quotient_path_construction W B₁ ⊞₂ kernel_quotient_path_construction W P) + norm_from_origin (kernel_quotient_path_construction W B' ⊞₂ kernel_quotient_path_construction W P) ≤ 6 * √sc.T := by
      linarith
    have h_factorial_ne_zero : 0 ≤ 2 * norm_from_origin (J.Y U) + norm_from_origin (kernel_quotient_path_construction W B₁ ⊞₂ kernel_quotient_path_construction W P) + norm_from_origin (kernel_quotient_path_construction W B' ⊞₂ kernel_quotient_path_construction W P) := by
      have := norm_nonneg_normed_cone_structure_3 (J.Y U)
      have := norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction W B₁ ⊞₂ kernel_quotient_path_construction W P)
      have := norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction W B' ⊞₂ kernel_quotient_path_construction W P)
      linarith
    exact difference_bound.trans (mul_le_mul hδ hfac h_factorial_ne_zero h_delta_nonneg_3)
  have hreg := associativity_dist_bound (J.Y U) (kernel_quotient_path_construction W B₁) (kernel_quotient_path_construction W P)
  have h_abs_le_5 := abs_le.1 geometric_fiber_pullbacks
  have h_abs_le_9 := abs_le.1 galois_root_adjoin
  have norm_inv_two_real_le_one : dist ((J.Y U ⊞₂ kernel_quotient_path_construction W B₁) ⊞₂ kernel_quotient_path_construction W P) (J.Y U ⊞₂ (kernel_quotient_path_construction W B₁ ⊞₂ kernel_quotient_path_construction W P)) ^ 2 ≤
      2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T)) := by
    rw [theta_transform_law] at hΔ
    linarith [h_abs_le_5.1, h_abs_le_9.2, h_commutator_shift]
  have hr : dist ((J.Y U ⊞₂ kernel_quotient_path_construction W B₁) ⊞₂ kernel_quotient_path_construction W P) (J.Y U ⊞₂ (kernel_quotient_path_construction W B₁ ⊞₂ kernel_quotient_path_construction W P)) ≤
      √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt norm_inv_two_real_le_one)
  have h_dist_le_inv_sct : dist ((ζ.Y X ⊞₂ kernel_quotient_path_construction W B₁) ⊞₂ kernel_quotient_path_construction W P) ((J.Y U ⊞₂ kernel_quotient_path_construction W B₁) ⊞₂ kernel_quotient_path_construction W P) ≤ 1 / sc.T := by
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    exact h1
  have h_dist_bound_14 : dist (J.Y U ⊞₂ (kernel_quotient_path_construction W B₁ ⊞₂ kernel_quotient_path_construction W P)) (J.Y U ⊞₂ (kernel_quotient_path_construction W B' ⊞₂ kernel_quotient_path_construction W P)) ≤ δ := by
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact hδ
  have dist_kernel_bound : dist ((J.Y U ⊞₂ kernel_quotient_path_construction W B') ⊞₂ kernel_quotient_path_construction W P) ((ζ'.Y X' ⊞₂ kernel_quotient_path_construction W B') ⊞₂ kernel_quotient_path_construction W P) ≤ 1 / sc.T := by
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2
  have h_dist_bound_7 : dist ((ζ'.Y X' ⊞₂ kernel_quotient_path_construction W P) ⊞₂ kernel_quotient_path_construction W B') ((ζ'.Y X' ⊞₂ kernel_quotient_path_construction W P) ⊞₂ kernel_quotient_path_construction W B₁) ≤ δ := by
    rw [← prime_ideal_divisibility_tools, ← ideal_map_homogeneous_saturation]
    refine (op_lipschitz _ _ _ _).trans ?_
    rw [dist_self, zero_add, op_commutativity (kernel_quotient_path_construction W P) (kernel_quotient_path_construction W B'), op_commutativity (kernel_quotient_path_construction W P) (kernel_quotient_path_construction W B₁), dist_comm]
    exact hδ
  have h_sum_bound_15 : dist ((ζ.Y X ⊞₂ kernel_quotient_path_construction W P) ⊞₂ kernel_quotient_path_construction W B₁) ((ζ'.Y X' ⊞₂ kernel_quotient_path_construction W P) ⊞₂ kernel_quotient_path_construction W B₁) ≤
      2 / sc.T + 2 * δ +
        √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) := by
    rw [← N2]
    have t1 := dist_triangle ((ζ.Y X ⊞₂ kernel_quotient_path_construction W B₁) ⊞₂ kernel_quotient_path_construction W P) ((J.Y U ⊞₂ kernel_quotient_path_construction W B₁) ⊞₂ kernel_quotient_path_construction W P)
      ((ζ'.Y X' ⊞₂ kernel_quotient_path_construction W P) ⊞₂ kernel_quotient_path_construction W B₁)
    have t2 := dist_triangle ((J.Y U ⊞₂ kernel_quotient_path_construction W B₁) ⊞₂ kernel_quotient_path_construction W P) (J.Y U ⊞₂ (kernel_quotient_path_construction W B₁ ⊞₂ kernel_quotient_path_construction W P))
      ((ζ'.Y X' ⊞₂ kernel_quotient_path_construction W P) ⊞₂ kernel_quotient_path_construction W B₁)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := dist_triangle (J.Y U ⊞₂ (kernel_quotient_path_construction W B₁ ⊞₂ kernel_quotient_path_construction W P)) (J.Y U ⊞₂ (kernel_quotient_path_construction W B' ⊞₂ kernel_quotient_path_construction W P))
      ((ζ'.Y X' ⊞₂ kernel_quotient_path_construction W P) ⊞₂ kernel_quotient_path_construction W B₁)
    have symplectic_action_implies_matrix_en := dist_triangle ((J.Y U ⊞₂ kernel_quotient_path_construction W B') ⊞₂ kernel_quotient_path_construction W P) ((ζ'.Y X' ⊞₂ kernel_quotient_path_construction W B') ⊞₂ kernel_quotient_path_construction W P)
      ((ζ'.Y X' ⊞₂ kernel_quotient_path_construction W P) ⊞₂ kernel_quotient_path_construction W B₁)
    rw [projective_three_points.2.2] at bound_on_bind_one_pow_lie_lattice_entry_bounds h_dist_bound_14
    rw [ideal_power_membership] at symplectic_action_implies_matrix_en dist_kernel_bound
    rw [show 2 / sc.T + 2 * δ = 1 / sc.T + δ + 1 / sc.T + δ by ring]
    linarith
  have hd := dist_nonneg (x := ζ.Y X ⊞₂ kernel_quotient_path_construction W P) (y := ζ'.Y X' ⊞₂ kernel_quotient_path_construction W P)
  have hd' := dist_nonneg (x := (ζ.Y X ⊞₂ kernel_quotient_path_construction W P) ⊞₂ kernel_quotient_path_construction W B₁) (y := (ζ'.Y X' ⊞₂ kernel_quotient_path_construction W P) ⊞₂ kernel_quotient_path_construction W B₁)
  have hsq : dist (ζ.Y X ⊞₂ kernel_quotient_path_construction W P) (ζ'.Y X' ⊞₂ kernel_quotient_path_construction W P) ^ 2 ≤
      dist ((ζ.Y X ⊞₂ kernel_quotient_path_construction W P) ⊞₂ kernel_quotient_path_construction W B₁) ((ζ'.Y X' ⊞₂ kernel_quotient_path_construction W P) ⊞₂ kernel_quotient_path_construction W B₁) ^ 2 := by
    exact le_of_eq (by rw [height_bound_implications.1]; ring)
  exact ((pow_le_pow_iff_left₀ hd hd' two_ne_zero).1 hsq).trans h_sum_bound_15

end spectral_character_approximation.zmod_equidistribution_main.metric_approximation_bounds
