import Proofs.viscosity_solution_equiv
import Proofs.quadratic_form_parallelogram
import Proofs.cone_norm_monotonicity
import Proofs.quadratic_form_bounds
import Proofs.potential_schur_bound

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation

variable {N n : ℕ}

open quadratic_form_and_circle_average cone_norm_monotonicity quadratic_form_volume_bounds potential_log_integral

theorem module_prop_n_assertion : prop_n_hypothesis_chain := by
  intro _ h_intro_var_37 h_weight_bound_6 _ height_with_unity_prepended h_valuation_norm h_bounded_2 bounded_submodule_family h_bounded h_bdd_submod h_29 N n C δ φ hδ hsup
  have hφ : smooth_scale_invariant φ := hsup.1
  obtain ⟨A₀, hA₀⟩ := h_bounded_2 N n C δ φ hsup
  have hA₁ : 0 ≤ max A₀ 0 := le_max_right _ _
  refine ⟨(2 * n + 1) * max A₀ 0, ?_⟩
  intro T ε hε η hη
  obtain ⟨iterated_linear_map, nilpotent_approx_bound⟩ := h_valuation_norm N n C.toCone T
  obtain ⟨mu_bound_def, h_threshold_le_t⟩ := hA₀ iterated_linear_map
  obtain ⟨ρ, hρ, h_rho_bound_2, hT₄⟩ := bounded_submodule_family N n C.toCone (max iterated_linear_map (3 * |mu_bound_def| + 2 * mu_bound_def ^ 2 * (volume (ball (0 : ℂ) 1)).toReal))
  obtain ⟨h_nilpotent_bound, h_nilpotent_approx⟩ := h_29 N (max (max iterated_linear_map (3 * |mu_bound_def| + 2 * mu_bound_def ^ 2 * (volume (ball (0 : ℂ) 1)).toReal)) (N * iterated_linear_map))
  set lift_modular := 3 * |mu_bound_def| + 2 * mu_bound_def ^ 2 * (volume (ball (0 : ℂ) 1)).toReal with h_moller_condition
  set class_zero_characterization := max (max iterated_linear_map lift_modular) (N * iterated_linear_map) with h_one_le_t_pow
  set opaque_weierstrass_existence_condition := max (max class_zero_characterization h_rho_bound_2) h_nilpotent_bound with eval_nonzero_5
  have h_nilpotent_le_defect : iterated_linear_map ≤ opaque_weierstrass_existence_condition := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have lift_le_defect : lift_modular ≤ opaque_weierstrass_existence_condition := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_defect_le_sum : h_rho_bound_2 ≤ opaque_weierstrass_existence_condition := le_trans (le_max_right _ _) (le_max_left _ _)
  have defect_commutator_bound : h_nilpotent_bound ≤ opaque_weierstrass_existence_condition := le_max_right _ _
  set η' := η / ((n + 1) * (2 + ε)) with h_eta_def
  have eta_bound : 0 < η' := by positivity
  have aeval_height_bound_height_valuation_bounds := ((h_bounded N n C δ φ ρ opaque_weierstrass_existence_condition hφ hρ η' eta_bound).and (h_bdd_submod N n C.toCone ρ opaque_weierstrass_existence_condition hρ η' eta_bound)).and
    (Ioo_mem_nhdsGT hρ)
  obtain ⟨s, ⟨hsC, h_witness_2⟩, hs⟩ := aeval_height_bound_height_valuation_bounds.exists
  have hs0 : 0 < s := hs.1
  refine ⟨s ^ 2 * η', by positivity, ?_⟩
  intro x X B L h_homogeneous_mul hadm hmax
  obtain ⟨h_complexity_nn, L', h_nonneg_14, spectrum_map_composition_2, h_sphere_subset, lift_zeros_mod_nilpotent⟩ := nilpotent_approx_bound X B L h_homogeneous_mul
  set X₁ : ℂ → complex_vector_main_multivariable_approximation N := fun z => exp (h_complexity_nn z) • X z with hX₁
  have h_analytic_at_2 : AnalyticOnNhd ℂ X (closedBall 0 1) := h_homogeneous_mul.2.1.1
  have hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.cone_set := fun z hz => (h_homogeneous_mul.1 z hz).1.1
  have h_analytic_on : AnalyticOnNhd ℂ X₁ (closedBall 0 1) := spectrum_map_composition_2.2.1.1
  have in_weighted_finsupp : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ∈ C.cone_set := fun z hz => (spectrum_map_composition_2.1 z hz).1.1
  obtain ⟨h_scalar_multiple, h_scalar_inv, scalar_invariance_result⟩ := scalar_multiple_invariance height_with_unity_prepended h_weight_bound_6 C (δ := δ) hφ h_analytic_at_2 (e := fun z => exp (h_complexity_nn z))
    (fun z hz => (h_nonneg_14 z hz).cexp) (fun z _ => Complex.exp_ne_zero _) hXC
  obtain ⟨c₀, hc₀⟩ := hadm.2.1
  have h_valid_params_2 : C.valid_params_structure x X₁ := h_scalar_multiple x ⟨c₀, hc₀⟩
  have defect_term_mono : C.modified_energy_functional δ φ ε X ≤ C.modified_energy_functional δ φ ε X₁ := by
    simp only [kahler_pair.modified_energy_functional]
    have h3 : normalized_schur_complement (X₁ 0) (deriv X₁ 0) = normalized_schur_complement (X 0) (deriv X 0) := scalar_invariance_result
    have h2 : C.weighted_log_integral δ φ X₁ = C.weighted_log_integral δ φ X := h_scalar_inv
    rw [h3, h2]
    nlinarith [lift_zeros_mod_nilpotent, hε]
  have defect_bound_2 : ∀ Y, C.valid_params_structure x Y → C.modified_energy_functional δ φ ε Y ≤ C.modified_energy_functional δ φ ε X₁ + s ^ 2 * η' :=
    fun Y hY => (hmax Y hY).trans (by linarith)
  obtain ⟨b, h_bounded_height_3n, hbF, h_lin_indep_3, h_b_in_ideal⟩ := h_threshold_le_t X₁ B L' spectrum_map_composition_2 h_sphere_subset
  have hba : AnalyticOnNhd ℂ b (closedBall 0 1) := h_bounded_height_3n.1
  have schur_complement_nonneg_2 : ∀ y : complex_vector_main_multivariable_approximation N, y ≠ 0 → ∀ V, 0 ≤ normalized_schur_complement y V := fun y hy V => ((h_weight_bound_6 N 0).2 y hy).2 V |>.2.1
  have h_nonzero_8 : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ≠ 0 := fun z hz => (in_weighted_finsupp z hz).1
  have le_max_left_2 : A₀ ≤ max A₀ 0 := le_max_left _ _
  have bounded_analytic : ∀ j, analytic_bounded_on_unit_ball opaque_weierstrass_existence_condition (fun z => z • b z j) ∧ deriv (fun z => z • b z j) 0 = b 0 j := fun j =>
    ⟨monotonicity_in_T (scaled_section_growth_and_deriv h_bounded_height_3n j).1 lift_le_defect, (scaled_section_growth_and_deriv h_bounded_height_3n j).2⟩
  have mem_v : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, C.busemann_retraction_structure (X₁ z) (z • b z j) := by
    intro j z hz i
    have := (hbF z hz).2.1 j.succ i
    simp only [Fin.cons_succ] at this
    rw [dotProduct_smul, this, smul_zero]
  have valuation_subring_div_cond : C.bounded_orthonormal_frame opaque_weierstrass_existence_condition X₁ B L' := cone_monotonicity_in_T spectrum_map_composition_2 h_nilpotent_le_defect
  have h_cone_fibration_2 : ∀ j, ∃ Y, C.cone_fibration_structure ρ h_rho_bound_2 X₁ (fun z => z • b z j) Y := fun j =>
    hT₄ X₁ B L' _ (cone_monotonicity_in_T spectrum_map_composition_2 (le_max_left _ _)) (monotonicity_in_T (scaled_section_growth_and_deriv h_bounded_height_3n j).1 (le_max_right _ _))
      (by simp) (mem_v j)
  choose Y hY using h_cone_fibration_2
  have h_cone_fibration : ∀ j, C.cone_fibration_structure ρ opaque_weierstrass_existence_condition X₁ (fun z => z • b z j) (Y j) := fun j => cone_analytic_condition_monotone_in_T (hY j) h_defect_le_sum
  have h_lower_bound_4 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ class_zero_characterization * ‖X₁ z‖ := fun z hz =>
    (cone_norm_lower_bound spectrum_map_composition_2 z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have h_analytic_bound_2 : ∀ j, ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ h_nilpotent_bound ∧
      cone_integral_curvature X₁ (fun z => z • b z j) a ≤
        (∫ z in ball (0 : ℂ) 1, complex_hessian_quadratic_form_main_multivariable_approximation (fun t => normalized_schur_complement (X₁ t) (t • b t j)) z 1) + 2 * max A₀ 0 * winding_number_integral X₁ := by
    intro j
    refine h_nilpotent_approx X₁ (fun z => z • b z j) (max A₀ 0) (monotonicity_in_T spectrum_map_composition_2.2.1 ((le_max_left _ _).trans (le_max_left _ _)))
      (monotonicity_in_T (scaled_section_growth_and_deriv h_bounded_height_3n j).1 ((le_max_right _ _).trans (le_max_left _ _))) h_lower_bound_4 ?_
    intro z hz
    refine ⟨h_sphere_subset z hz, ?_⟩
    have coordinate_satisfies_H : ‖z‖ = 1 := by simpa using hz
    have coeff_complex_height_bound := sphere_subset_closedBall hz
    rw [pairing_scalar_invariance, coordinate_satisfies_H, one_pow, one_mul]
    refine le_trans ?_ ((h_lin_indep_3 z hz).2.1.trans le_max_left_2)
    exact Finset.single_le_sum (f := fun j => normalized_schur_complement (X₁ z) (b z j)) (fun i _ => schur_complement_nonneg_2 _ (h_nonzero_8 z coeff_complex_height_bound) _)
      (Finset.mem_univ j)
  choose a ha₁ ha₂ ha₃ using h_analytic_bound_2
  have reduce_polynomial_identity_to_S : ∀ j, normalized_schur_complement (X₁ 0) (b 0 j) ≤ Real.circleAverage (fun z => C.submodule_x δ φ (X₁ z) (z • b z j)) 0 1 +
      2 * η' + ε * (cone_integral_curvature X₁ (fun z => z • b z j) (a j) + η') := by
    intro j
    obtain ⟨h_is_integral_20, hermitian_matrix_eq⟩ := hsC X₁ B L' _ (Y j) valuation_subring_div_cond (bounded_analytic j).1 (h_cone_fibration j)
    obtain ⟨heI, h_result_13⟩ := h_witness_2 X₁ B L' _ (Y j) (a j) valuation_subring_div_cond (bounded_analytic j).1 (h_cone_fibration j) (ha₁ j) ((ha₂ j).trans defect_commutator_bound)
    have key := circle_average_bound_quadratic_form_and_circle_average (y := X₁ 0) (W := deriv X₁ 0) (U := b 0 j) (G := C.modified_energy_functional δ φ ε X₁)
      (θ := s ^ 2 * η') hε.le h_is_integral_20 heI ?_ hermitian_matrix_eq h_result_13
    · simp only [kahler_pair.modified_energy_functional] at key
      have pfaffian_as_determinant_of_submatrix : 0 < s ^ 2 := by positivity
      have : s ^ 2 * (normalized_schur_complement (X₁ 0) (b 0 j) - (Real.circleAverage (fun z => C.submodule_x δ φ (X₁ z) (z • b z j)) 0 1 +
          2 * η' + ε * (cone_integral_curvature X₁ (fun z => z • b z j) (a j) + η'))) ≤ 0 := by nlinarith
      nlinarith
    intro t ht
    have h_sub : t ∈ ball (0 : ℂ) ρ := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hs0] at ht
      rw [mem_ball_zero_iff, ht]; exact hs.2
    obtain ⟨h_decomp_10, h_second, log_height_nonneg_5, h_diff_at_7⟩ := analytic_family_properties (h_cone_fibration j) h_sub
    obtain ⟨coordinate_satisfies_H, hz2, hz3⟩ := scalar_multiple_invariance height_with_unity_prepended h_weight_bound_6 C (δ := δ) hφ h_decomp_10 (e := fun z => exp (-t * a j z))
      (fun z hz => ((analyticAt_const.mul (ha₁ j z hz))).cexp) (fun z _ => Complex.exp_ne_zero _) h_second
    have coord_satisfies_h := coordinate_satisfies_H x ⟨exp (h_complexity_nn 0) * c₀, by rw [log_height_nonneg_5]; simp only [X₁, hc₀, smul_smul]⟩
    have hg := defect_bound_2 _ coord_satisfies_h
    simp only [kahler_pair.modified_energy_functional] at hg
    have e2 : C.weighted_log_integral δ φ (fun z => exp (-t * a j z) • Y j t z) = C.weighted_log_integral δ φ (Y j t) := hz2
    have eval_rename_sum_inr_eq_aeval_map : normalized_schur_complement ((fun z => exp (-t * a j z) • Y j t z) 0) (deriv (fun z => exp (-t * a j z) • Y j t z) 0) =
        normalized_schur_complement (X₁ 0) (deriv X₁ 0 + t • b 0 j) := by
      rw [show (fun z => exp (-t * a j z) • Y j t z) 0 = exp (-t * a j 0) • Y j t 0 from rfl, hz3, log_height_nonneg_5, h_diff_at_7,
        (bounded_analytic j).2]
    rw [e2, eval_rename_sum_inr_eq_aeval_map] at hg
    simpa [kahler_pair.modified_energy_functional] using hg
  have h_circle_avg := circle_average_bound_scalar_invariance_and_analytic_bounds height_with_unity_prepended C (δ := δ) hφ h_analytic_on hba in_weighted_finsupp (fun z hz => (h_lin_indep_3 z hz).1)
  have fourier_parity := quantity_nonneg X₁
  have h_etale_field : ∑ j, cone_integral_curvature X₁ (fun z => z • b z j) (a j) ≤ (2 * n + 1) * max A₀ 0 * (1 + winding_number_integral X₁) := by
    have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ha₃ j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_right le_max_left_2 (by linarith : (0:ℝ) ≤ 1 + winding_number_integral X₁), mul_nonneg hA₁ fourier_parity]
  have hS := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => reduce_polynomial_identity_to_S j)
  have hsplit : ∑ j, (Real.circleAverage (fun z => C.submodule_x δ φ (X₁ z) (z • b z j)) 0 1 + 2 * η' +
      ε * (cone_integral_curvature X₁ (fun z => z • b z j) (a j) + η')) =
      ∑ j, Real.circleAverage (fun z => C.submodule_x δ φ (X₁ z) (z • b z j)) 0 1 +
        ε * ∑ j, cone_integral_curvature X₁ (fun z => z • b z j) (a j) + n * ((2 + ε) * η') := by
    rw [Finset.mul_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
    ring
  rw [hsplit] at hS
  have h_mul_le_mul := mul_le_mul_of_nonneg_left h_etale_field hε.le
  have h_idempotent : (2 * n + 1) * max A₀ 0 * (1 + winding_number_integral X₁) ≤ (2 * n + 1) * max A₀ 0 * (1 + winding_number_integral X) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_mul_le_mul_9 := mul_le_mul_of_nonneg_left h_idempotent hε.le
  have n_mul_bound : (n : ℝ) * ((2 + ε) * η') ≤ η := by
    have : (n : ℝ) * ((2 + ε) * η') = n / (n + 1) * η := by
      rw [h_eta_def]; field_simp
    rw [this]
    have : (n : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have h_val_bound_13 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hg0 : 0 < gram_matrix_of_function (Fin.cons (X₁ 0) (b 0) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) :=
    ((h_weight_bound_6 N (n + 1)).1 _).2.1.2 (hbF 0 h_val_bound_13).2.2
  have h_extra_32 := volume_sum_log_inequality h_weight_bound_6 (h_nonzero_8 0 h_val_bound_13) hg0
  have ideal_restriction_norm_bound := schur_convexity_bound height_with_unity_prepended C hφ h_analytic_on hba hbF (fun z hz => ⟨h_sphere_subset z hz, (h_lin_indep_3 z hz).2.2⟩)
  have hcmp := potential_monotone_in_delta height_with_unity_prepended h_weight_bound_6 h_intro_var_37 C hδ hφ h_analytic_on in_weighted_finsupp
  have h_phi_eval_eq : φ (X₁ 0) = φ x := by
    have hc : c₀ ≠ 0 := by
      rintro rfl
      exact (hXC 0 h_val_bound_13).1 (by rw [hc₀, zero_smul])
    rw [show X₁ 0 = (exp (h_complexity_nn 0) * c₀) • x by simp only [X₁, hc₀, smul_smul]]
    exact hφ.2 _ _ (mul_ne_zero (Complex.exp_ne_zero _) hc)
  have h2 : C.weighted_log_integral δ φ X₁ = C.weighted_log_integral δ φ X := h_scalar_inv
  rw [h_phi_eval_eq] at ideal_restriction_norm_bound
  have hfin : (n : ℝ) - ∑ j, normalized_schur_complement (X₁ 0) (b 0 j) ≤ φ x + C.weighted_log_integral δ φ X := by
    linarith [h_extra_32, ideal_restriction_norm_bound, hcmp, h2]
  linarith [hS, h_circle_avg, h_mul_le_mul, h_mul_le_mul_9, n_mul_bound, hfin]

end bounded_height_framework.main_multivariable_approximation
