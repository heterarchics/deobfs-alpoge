module
public import Proofs.uniform_torsion_bound
public import Proofs.admissible_valuation_limit
public import Proofs.witt_vector_frobenius
public import Proofs.toroidal_transform_norm

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.truncation_asymptotic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {N : filtration_pair M}

theorem scaling_relation_truncation_asymptotic_bounds {C : ℝ≥0} (valuation_compat_3 : C ≠ 0) {x y : M.F} {e : val_preserving_equiv_subgroup (M.Sub Unit)} {c : ℝ}
    (h : entropy_decomposition_determinant.module_map_teichmuller.corner_distance_structure x (e • C⁻¹ • y) c) : entropy_decomposition_determinant.module_map_teichmuller.corner_distance_structure (C • x) (e • y) (C * c) := by
  have hC' : (C : ℝ) ≠ 0 := by exact_mod_cast valuation_compat_3
  have h_coeff_bound_8 : C⁻¹ ≠ 0 := inv_ne_zero valuation_compat_3
  unfold entropy_decomposition_determinant.module_map_teichmuller.corner_distance_structure at h ⊢
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have h1 := h.1 (a / C)
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply valuation_compat_3, val_preserving_equiv_subgroup.smul_step_eq_apply]
    rw [val_preserving_equiv_subgroup.smul_step_eq_apply, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_coeff_bound_8] at h1
    have e1 : (a / C - c) / ((C⁻¹ : ℝ≥0) : ℝ) = a - C * c := by
      rw [NNReal.coe_inv]; field_simp
    rwa [e1] at h1
  · have h2 := h.2 (a / C)
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply valuation_compat_3, val_preserving_equiv_subgroup.smul_step_eq_apply]
    rw [val_preserving_equiv_subgroup.smul_step_eq_apply, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_coeff_bound_8] at h2
    have e2 : a / C / ((C⁻¹ : ℝ≥0) : ℝ) = a := by rw [NNReal.coe_inv]; field_simp
    have eval_rename_sum_inr_eq_aeval_map : (a - C * c) / C = a / C - c := by field_simp
    rw [e2] at h2
    rw [eval_rename_sum_inr_eq_aeval_map]
    exact h2

theorem p_power_th_power_identity (D : ℕ) (s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    ((spectral_character_approximation.witt_vector_p_adic_framework.inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ^ p ^ D = s := by
  have h := (iterateFrobeniusEquiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p D).apply_symm_apply (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)
  rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at h
  exact h

theorem valuation_and_height_bounds {w : M.F} (hn : norm_from_origin (complex_place_gaussian_factor p (entropy_decomposition_determinant.module_map_teichmuller.three_point_finset p) (entropy_decomposition_determinant.module_map_teichmuller.three_branch_moment_function N.up w N.eval_composed_with_w_nonzero)) = norm_from_origin w)
    (bound_monotone_exponent : inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ N.up) (complex_place_gaussian_factor p (entropy_decomposition_determinant.module_map_teichmuller.three_point_finset p) (entropy_decomposition_determinant.module_map_teichmuller.three_branch_moment_function N.up w N.eval_composed_with_w_nonzero)) = inner_product_form N.up w)
    (hdn : inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ N.eval_composed_with_w_nonzero) (complex_place_gaussian_factor p (entropy_decomposition_determinant.module_map_teichmuller.three_point_finset p) (entropy_decomposition_determinant.module_map_teichmuller.three_branch_moment_function N.up w N.eval_composed_with_w_nonzero)) = inner_product_form N.eval_composed_with_w_nonzero w) :
    martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) N.up (complex_place_gaussian_factor p (entropy_decomposition_determinant.module_map_teichmuller.three_point_finset p) (entropy_decomposition_determinant.module_map_teichmuller.three_branch_moment_function N.up w N.eval_composed_with_w_nonzero)) = -inner_product_form N.eval_composed_with_w_nonzero w ∧
      martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty N.eval_composed_with_w_nonzero (complex_place_gaussian_factor p (entropy_decomposition_determinant.module_map_teichmuller.three_point_finset p) (entropy_decomposition_determinant.module_map_teichmuller.three_branch_moment_function N.up w N.eval_composed_with_w_nonzero)) = -inner_product_form N.up w ∧
      (complex_place_gaussian_factor p (entropy_decomposition_determinant.module_map_teichmuller.three_point_finset p) (entropy_decomposition_determinant.module_map_teichmuller.three_branch_moment_function N.up w N.eval_composed_with_w_nonzero)).sup_value ≤ -inner_product_form N.up w - inner_product_form N.eval_composed_with_w_nonzero w := by
  set h := complex_place_gaussian_factor p (entropy_decomposition_determinant.module_map_teichmuller.three_point_finset p) (entropy_decomposition_determinant.module_map_teichmuller.three_branch_moment_function N.up w N.eval_composed_with_w_nonzero) with hh
  have H := limit_satisfies_property p (entropy_decomposition_determinant.module_map_teichmuller.three_point_finset p) (entropy_decomposition_determinant.module_map_teichmuller.three_branch_moment_function N.up w N.eval_composed_with_w_nonzero)
  rw [← hh] at H
  have height_zero_one_bound_2 : ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) ≠ ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := by simp
  have h_coeff_zero : ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have const_integrable : ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have h_le_two_s_minus_t : N.up ⊞₂ N.eval_composed_with_w_nonzero = 0 := N.top_relation
  have sum_eq_zero_2 : N.eval_composed_with_w_nonzero ⊞₂ N.up = 0 := N.top_relation.symm
  have u0 := martingale_type_via_monotone_linear_growth.height_subadditivity_limit (ξ := h) (s := ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) (z := N.up) (z' := N.eval_composed_with_w_nonzero)
  rw [h_le_two_s_minus_t, martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, hdn] at u0
  have scaled_sequence_is_cauchy := martingale_type_via_monotone_linear_growth.height_subadditivity_limit (ξ := h) (s := OnePoint.infty) (z := N.eval_composed_with_w_nonzero) (z' := N.up)
  rw [sum_eq_zero_2, martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, bound_monotone_exponent] at scaled_sequence_is_cauchy
  have relative_measure_of_cell_submodule := triangle_inequality_circumradius_bound p h_coeff_zero N.up 0 H.fin
  rw [martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, op_zero_right, inner_symm_normed_cone_structure, bound_monotone_exponent] at relative_measure_of_cell_submodule
  have li := triangle_inequality_circumradius_bound p h_coeff_zero 0 N.eval_composed_with_w_nonzero H.fin
  rw [martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, midpoint_zero_left, inner_symm_normed_cone_structure, hdn] at li
  have c1 := martingale_type_via_monotone_linear_growth.sup_norm_upper_bound (ξ := h) (s := ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) (z := w)
  have c2 := (le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_3 w (h.support_pair ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))))
  rw [martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3, hn] at c2
  have hE := H.eq
  have hsum : martingale_type_via_monotone_linear_growth.divisibility_relation (entropy_decomposition_determinant.module_map_teichmuller.three_point_finset p) (entropy_decomposition_determinant.module_map_teichmuller.three_branch_moment_function N.up w N.eval_composed_with_w_nonzero) h =
      martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) N.up h + martingale_type_via_monotone_linear_growth.lipschitz_extension ((1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) w h +
        martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty N.eval_composed_with_w_nonzero h - h.sup_value := by
    classical
    unfold martingale_type_via_monotone_linear_growth.divisibility_relation entropy_decomposition_determinant.module_map_teichmuller.three_point_finset
    rw [Finset.sum_insert (by simp [height_zero_one_bound_2, h_coeff_zero]), Finset.sum_insert (by simp [const_integrable]), Finset.sum_singleton]
    simp [entropy_decomposition_determinant.module_map_teichmuller.three_branch_moment_function, height_zero_one_bound_2.symm, h_coeff_zero.symm, const_integrable.symm]
    ring
  rw [hsum, hn] at hE
  have hsq : norm_from_origin w ^ 2 = norm_from_origin w * norm_from_origin w := sq _
  refine ⟨by linarith, by linarith, by linarith⟩

theorem existence_of_bounded_function_with_asymptotics (zeta_vanishes_on_singleton : ∀ a, N.up.pushforward_measure {a} = 0) (h_nu_in_lattice : N.up.step_mean = 0)
    (h_det_nonzero : N.eval_composed_with_w_nonzero.step_mean = 0) {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤)
    (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ} (hfp : ∀ D, D₀ ≤ D → N.bounded_lattice_approximation p D c y) :
    ∃ ξ : linear_recurrence_and_polynomial_bounds p M, ξ.martingale_integrable ∧
      (∃ K : ℝ, ∀ s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ, (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ≠ 1 → ∀ D : ℕ,
        entropy_decomposition_determinant.module_map_teichmuller.corner_distance_structure (ξ.support_pair ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))
          (units_to_order_iso_sub (N.tor p D (spectral_character_approximation.witt_vector_p_adic_framework.inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D s))⁻¹ • y) (K / (p : ℝ) ^ D)) ∧
      martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) N.up ξ = -inner_product_form N.eval_composed_with_w_nonzero y ∧
      martingale_type_via_monotone_linear_growth.lipschitz_extension OnePoint.infty N.eval_composed_with_w_nonzero ξ = -inner_product_form N.up y ∧
      ξ.sup_value ≤ -inner_product_form N.up y - inner_product_form N.eval_composed_with_w_nonzero y := by
  obtain ⟨C, c_pos, box_extension_bound⟩ := exists_uniform_torsion_bound zeta_vanishes_on_singleton htop hbot hfp
  have valuation_compat_3 : C ≠ 0 := c_pos.ne'
  have cramer_rule_det : (C : ℝ) ≠ 0 := by exact_mod_cast valuation_compat_3
  set h := complex_place_gaussian_factor p (entropy_decomposition_determinant.module_map_teichmuller.three_point_finset p) (entropy_decomposition_determinant.module_map_teichmuller.three_branch_moment_function N.up (C⁻¹ • y) N.eval_composed_with_w_nonzero) with hh
  have last_component_7 : ∀ s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p), h.support_pair s = twist_map_composition N (C⁻¹ • y) s := fun s =>
    limit_component_identity p (entropy_decomposition_determinant.module_map_teichmuller.three_point_finset p) (entropy_decomposition_determinant.module_map_teichmuller.three_branch_moment_function N.up (C⁻¹ • y) N.eval_composed_with_w_nonzero) s
  have aux_result : ∀ s : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ, (s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) ≠ 1 → ∀ D : ℕ,
      entropy_decomposition_determinant.module_map_teichmuller.corner_distance_structure (h.support_pair ((s : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)))
        (units_to_order_iso_sub (N.tor p D (spectral_character_approximation.witt_vector_p_adic_framework.inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D s))⁻¹ • C⁻¹ • y) (3 / (p : ℝ) ^ D) := by
    intro s hs D
    have h1 := box_extension_bound D (spectral_character_approximation.witt_vector_p_adic_framework.inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D s) (by rw [p_power_th_power_identity]; exact hs)
    rw [p_power_th_power_identity] at h1
    rw [last_component_7]
    exact h1
  obtain ⟨hn, bound_monotone_exponent, hdn⟩ := toroidal_norm_invariance.toroidal_transform_preserves_norm zeta_vanishes_on_singleton h_nu_in_lattice h_det_nonzero htop hbot c_pos aux_result
  obtain ⟨drop_first_var_aeval, G_i_w_is_eval, determinant_nat_abs⟩ := valuation_and_height_bounds hn bound_monotone_exponent hdn
  have H := limit_satisfies_property p (entropy_decomposition_determinant.module_map_teichmuller.three_point_finset p) (entropy_decomposition_determinant.module_map_teichmuller.three_branch_moment_function N.up (C⁻¹ • y) N.eval_composed_with_w_nonzero)
  rw [← hh] at H
  have hiu : inner_product_form N.up (C⁻¹ • y) = (C⁻¹ : ℝ≥0) * inner_product_form N.up y := inner_smul_right_normed_cone_structure _ _ _
  have fiber_product_construction : inner_product_form N.eval_composed_with_w_nonzero (C⁻¹ • y) = (C⁻¹ : ℝ≥0) * inner_product_form N.eval_composed_with_w_nonzero y := inner_smul_right_normed_cone_structure _ _ _
  rw [NNReal.coe_inv] at hiu fiber_product_construction
  refine ⟨C • h, H.fin.smul C, ⟨3 * C, fun s hs D => ?_⟩, ?_, ?_, ?_⟩
  · rw [martingale_type_via_monotone_linear_growth.smul_eq_filtration_winding_number_lattice]
    have h2 := scaling_relation_truncation_asymptotic_bounds valuation_compat_3 (aux_result s hs D)
    have e : (3 * (C : ℝ)) / (p : ℝ) ^ D = C * (3 / (p : ℝ) ^ D) := by ring
    rw [e]
    exact h2
  · rw [martingale_type_via_monotone_linear_growth.eval_smul_martingale_evaluation_projection_properties, drop_first_var_aeval, fiber_product_construction]
    field_simp
  · rw [martingale_type_via_monotone_linear_growth.eval_smul_martingale_evaluation_projection_properties, G_i_w_is_eval, hiu]
    field_simp
  · have main_theorem_assembly_3 : (C • h).sup_value = C * h.sup_value := by
      unfold martingale_type_via_monotone_linear_growth.sup_value
      rw [martingale_type_via_monotone_linear_growth.norm_scalar_mul_martingale_evaluation_projection_properties, ENNReal.toReal_mul, ENNReal.coe_toReal]
    rw [main_theorem_assembly_3]
    have spectrum_map_comp : (0 : ℝ) ≤ C := C.2
    have e : -inner_product_form N.up y - inner_product_form N.eval_composed_with_w_nonzero y = C * ((C : ℝ)⁻¹ * -inner_product_form N.up y - (C : ℝ)⁻¹ * inner_product_form N.eval_composed_with_w_nonzero y) := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ spectrum_map_comp
    rw [hiu, fiber_product_construction] at determinant_nat_abs
    linarith

end spectral_character_approximation.cone_evaluation_bounds.truncation_asymptotic_bounds
