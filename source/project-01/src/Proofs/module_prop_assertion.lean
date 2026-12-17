import Proofs.cone_bound_implication_chain
import Proofs.quadratic_form_parallelogram
import Proofs.cone_norm_monotonicity
import Proofs.quadratic_form_bounds_2
import Proofs.analytic_scalar_invariance

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain

open bounded_height_framework_2.main_multivariable_approximation.quadratic_form_and_circle_average (circle_average_bound_quadratic_form_and_circle_average pairing_scalar_invariance)
open bounded_height_framework_2.main_multivariable_approximation.cone_norm_monotonicity (monotonicity_in_T cone_monotonicity_in_T cone_analytic_condition_monotone_in_T dirichlet_lower_bound quantity_nonneg
  analytic_family_properties)
open bounded_height_framework_2.main_multivariable_approximation.quadratic_form_volume_bounds (volume_sum_log_inequality)
open bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.scalar_invariance_and_analytic_bounds (pair_monotonicity_in_T componentwise_bounded_family analytic_composition_polynomial_eval deriv_scalar_mul_at_zero
  pair_condition_scalar_invariant)

theorem module_prop_n_assertion : prop_n_hypothesis_chain := by
  intro _ h_intro_var_59 h_weight_bound_8 h_regularization h_valuation_norm h_bdd_submod h_35 h_intro_43 height_with_unity_prepended h_prop_4 h_bounded_4 bounded_submodule_family h_bounded_3 N n C δ φ hδ hsup
  have hφ : smooth_scale_invariant φ := hsup.1
  obtain ⟨A₀, hA₀⟩ := h_bounded_4 N n C δ φ hsup
  have hA₁ : 0 ≤ max A₀ 0 := le_max_right _ _
  have le_max_left_2 : A₀ ≤ max A₀ 0 := le_max_left _ _
  refine ⟨(2 * n + 1) * max A₀ 0, ?_⟩
  intro T ε hε η hη
  obtain ⟨iterated_linear_map, nilpotent_approx_bound⟩ := h_valuation_norm N n C.toCone T
  obtain ⟨periodicity_data_structure, h_symplectic_invariance⟩ := h_prop_4 N n C.toPair (max T iterated_linear_map)
  obtain ⟨mu_bound_def, h_threshold_le_t⟩ := hA₀ periodicity_data_structure
  obtain ⟨ρ, hρ, h_rho_bound_3, hT₄⟩ := bounded_submodule_family N n C.toPair (max periodicity_data_structure mu_bound_def)
  obtain ⟨h_nilpotent_bound, h_nilpotent_approx⟩ := h_35 N (max (max iterated_linear_map (N * iterated_linear_map)) h_rho_bound_3)
  set summed_defect_commutator_unprimed := max (max (max iterated_linear_map periodicity_data_structure) h_rho_bound_3) h_nilpotent_bound with eval_nonzero_5
  have h_nilpotent_le_defect : iterated_linear_map ≤ summed_defect_commutator_unprimed := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have periodicity_le_defect : periodicity_data_structure ≤ summed_defect_commutator_unprimed := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have h_defect_le_sum : h_rho_bound_3 ≤ summed_defect_commutator_unprimed := le_trans (le_max_right _ _) (le_max_left _ _)
  have defect_commutator_bound : h_nilpotent_bound ≤ summed_defect_commutator_unprimed := le_max_right _ _
  set η' := η / ((n + 1) * (2 + ε)) with h_eta_def
  have eta_bound : 0 < η' := by positivity
  have aeval_homogeneous_scaling_independence_valuation := ((h_bounded_3 N n C δ φ ρ summed_defect_commutator_unprimed hφ hρ η' eta_bound).and (h_bdd_submod N n C.toCone ρ summed_defect_commutator_unprimed hρ η' eta_bound)).and
    (Ioo_mem_nhdsGT hρ)
  obtain ⟨s, ⟨hsC, h_witness_3⟩, hs⟩ := aeval_homogeneous_scaling_independence_valuation.exists
  have hs0 : 0 < s := hs.1
  refine ⟨s ^ 2 * η', by positivity, ?_⟩
  intro x X c L B M v h_analytic_at_4 h_homogeneous_mul hadm hvol hmax
  obtain ⟨h_complexity_nn, M', h_nonneg_17, spectrum_map_composition, h_sphere_subset, lift_zeros_mod_nilpotent⟩ := nilpotent_approx_bound X B M h_homogeneous_mul
  set X₁ : ℂ → complex_vector_main_multivariable_approximation N := fun z => exp (h_complexity_nn z) • X z with hX₁
  obtain ⟨L', hL'⟩ := h_symplectic_invariance X c L h_complexity_nn B M B M' (pair_monotonicity_in_T h_analytic_at_4 (le_max_left _ _)) h_nonneg_17
    (cone_monotonicity_in_T h_homogeneous_mul (le_max_left _ _)) (cone_monotonicity_in_T spectrum_map_composition (le_max_right _ _))
  have h_analytic_at_2 : AnalyticOnNhd ℂ X (closedBall 0 1) := h_homogeneous_mul.2.1.1
  have hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.matrix_factorization_consequence := fun z hz => (h_homogeneous_mul.1 z hz).1.1
  have h_analytic_on : AnalyticOnNhd ℂ X₁ (closedBall 0 1) := spectrum_map_composition.2.1.1
  have in_weighted_finsupp : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ∈ C.matrix_factorization_consequence := fun z hz => (spectrum_map_composition.1 z hz).1.1
  obtain ⟨h_scalar_multiple, h_scalar_inv, scalar_invariance_result⟩ := scalar_invariance_and_analytic_bounds.scalar_multiple_invariance height_with_unity_prepended h_weight_bound_8 h_regularization h_intro_43 C (δ := δ) hφ h_analytic_at_2
    (e := fun z => exp (h_complexity_nn z)) (fun z hz => (h_nonneg_17 z hz).cexp) (fun z _ => Complex.exp_ne_zero _) hXC hadm.1.2
  obtain ⟨c₀, hc₀⟩ := hadm.2.1
  have h_valid_params_2 : C.pos_def_separated_adjoint_bounded x X₁ := h_scalar_multiple x ⟨c₀, hc₀⟩
  have iterated_filter_mem : ∀ z ∈ ball (0 : ℂ) 1, X₁ z ∈ C.nondegenerate_locus := h_valid_params_2.1.2
  have defect_term_mono : C.modified_energy_functional δ φ ε X ≤ C.modified_energy_functional δ φ ε X₁ := by
    simp only [kahler_pair.modified_energy_functional]
    have h3 : normalized_schur_complement (X₁ 0) (deriv X₁ 0) = normalized_schur_complement (X 0) (deriv X 0) := scalar_invariance_result
    have h2 : C.weighted_log_integral δ φ X₁ = C.weighted_log_integral δ φ X := h_scalar_inv
    rw [h3, h2]
    nlinarith [lift_zeros_mod_nilpotent, hε]
  have defect_bound_2 : ∀ Y, C.pos_def_separated_adjoint_bounded x Y → C.modified_energy_functional δ φ ε Y ≤ C.modified_energy_functional δ φ ε X₁ + s ^ 2 * η' :=
    fun Y hY => (hmax Y hY).trans (by linarith)
  obtain ⟨b, h_bounded_height_3n, h_b_in_ideal, h_lin_indep_5, hbF⟩ := h_threshold_le_t X₁ c L' hL' h_sphere_subset
  have hba : AnalyticOnNhd ℂ b (closedBall 0 1) := h_bounded_height_3n.1
  have hbja : ∀ j, AnalyticOnNhd ℂ (fun z => b z j) (closedBall 0 1) := fun j z hz =>
    analyticAt_pi_iff.1 (hba z hz) j
  set w : Fin n → ℂ → complex_vector_main_multivariable_approximation N := fun j z => eval_polynomial_family C.field (X₁ z) (b z j) with hw
  have hwa : ∀ j, AnalyticOnNhd ℂ (w j) (closedBall 0 1) := fun j => analytic_composition_polynomial_eval C.field h_analytic_on (hbja j)
  have schur_complement_nonneg_2 : ∀ y : complex_vector_main_multivariable_approximation N, y ≠ 0 → ∀ V, 0 ≤ normalized_schur_complement y V := fun y hy V => ((h_weight_bound_8 N 0).2 y hy).2 V |>.2.1
  have h_nonzero_12 : ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ≠ 0 := fun z hz => (in_weighted_finsupp z hz).1
  have h_val_bound_12 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have h_cone_fibration_2 : ∀ j, analytic_bounded_on_unit_ball h_rho_bound_3 (fun z => z • w j z) ∧ ∃ Y, C.good_family_structure ρ h_rho_bound_3 X₁ (fun z => z • w j z) Y ∧
      ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, X₁ z ∈ C.nondegenerate_locus → Y t z ∈ C.nondegenerate_locus := fun j =>
    hT₄ X₁ c L' (fun z => b z j) (pair_monotonicity_in_T hL' (le_max_left _ _))
      (monotonicity_in_T (componentwise_bounded_family h_bounded_height_3n j) (le_max_right _ _))
  have bounded_analytic : ∀ j, analytic_bounded_on_unit_ball h_rho_bound_3 (fun z => z • w j z) := fun j => (h_cone_fibration_2 j).1
  have h_snd_proj := fun j => (h_cone_fibration_2 j).2
  choose Y hY h_diag_nonneg using h_snd_proj
  have deriv_norm_bound : ∀ j, deriv (fun z => z • w j z) 0 = w j 0 := fun j =>
    deriv_scalar_mul_at_zero ((hwa j 0 h_val_bound_12).differentiableAt)
  have h_cone_fibration : ∀ j, C.good_family_structure ρ summed_defect_commutator_unprimed X₁ (fun z => z • w j z) (Y j) := fun j => cone_analytic_condition_monotone_in_T (hY j) h_defect_le_sum
  have hVx : ∀ j, analytic_bounded_on_unit_ball summed_defect_commutator_unprimed (fun z => z • w j z) := fun j => monotonicity_in_T (bounded_analytic j) h_defect_le_sum
  have h_lower_bound_7 : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ max (max iterated_linear_map (N * iterated_linear_map)) h_rho_bound_3 * ‖X₁ z‖ := fun z hz =>
    (dirichlet_lower_bound spectrum_map_composition z hz).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _))
  have h_analytic_bound_2 : ∀ j, ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a (closedBall 0 1) ∧ ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2 ≤ h_nilpotent_bound ∧
      cone_integral_curvature X₁ (fun z => z • w j z) a ≤
        (∫ z in ball (0 : ℂ) 1, quadratic_defect (fun t => normalized_schur_complement (X₁ t) (t • w j t)) z 1) + 2 * max A₀ 0 * winding_number_integral X₁ := by
    intro j
    refine h_nilpotent_approx X₁ (fun z => z • w j z) (max A₀ 0)
      (monotonicity_in_T spectrum_map_composition.2.1 ((le_max_left _ _).trans (le_max_left _ _))) (monotonicity_in_T (bounded_analytic j) (le_max_right _ _))
      h_lower_bound_7 ?_
    intro z hz
    refine ⟨h_sphere_subset z hz, ?_⟩
    have coordinate_satisfies_H : ‖z‖ = 1 := by simpa using hz
    have coeff_complex_height_bound := sphere_subset_closedBall hz
    rw [pairing_scalar_invariance, coordinate_satisfies_H, one_pow, one_mul]
    refine le_trans ?_ ((h_lin_indep_5 z hz).2.1.trans le_max_left_2)
    exact Finset.single_le_sum (f := fun j => normalized_schur_complement (X₁ z) (w j z)) (fun i _ => schur_complement_nonneg_2 _ (h_nonzero_12 z coeff_complex_height_bound) _)
      (Finset.mem_univ j)
  choose a ha₁ ha₂ ha₃ using h_analytic_bound_2
  have reduce_polynomial_identity_to_S : ∀ j, normalized_schur_complement (X₁ 0) (w j 0) ≤ Real.circleAverage (fun z => C.eval_2 δ φ (X₁ z) (z • w j z)) 0 1 +
      2 * η' + ε * (cone_integral_curvature X₁ (fun z => z • w j z) (a j) + η') := by
    intro j
    obtain ⟨h_is_integral_29, hermitian_matrix_eq⟩ := hsC X₁ c L' _ (Y j) (pair_monotonicity_in_T hL' periodicity_le_defect) (hVx j) (h_cone_fibration j)
    obtain ⟨heI, h_result_26⟩ := h_witness_3 X₁ B M' _ (Y j) (a j) (cone_monotonicity_in_T spectrum_map_composition h_nilpotent_le_defect) (hVx j) (h_cone_fibration j) (ha₁ j)
      ((ha₂ j).trans defect_commutator_bound)
    have key := circle_average_bound_quadratic_form_and_circle_average (y := X₁ 0) (W := deriv X₁ 0) (U := w j 0) (G := C.modified_energy_functional δ φ ε X₁)
      (θ := s ^ 2 * η') hε.le h_is_integral_29 heI ?_ hermitian_matrix_eq h_result_26
    · simp only [kahler_pair.modified_energy_functional] at key
      have pfaffian_as_determinant_of_submatrix : 0 < s ^ 2 := by positivity
      have : s ^ 2 * (normalized_schur_complement (X₁ 0) (w j 0) - (Real.circleAverage (fun z => C.eval_2 δ φ (X₁ z) (z • w j z)) 0 1 +
          2 * η' + ε * (cone_integral_curvature X₁ (fun z => z • w j z) (a j) + η'))) ≤ 0 := by nlinarith
      nlinarith
    intro t ht
    have h_sub_2 : t ∈ ball (0 : ℂ) ρ := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hs0] at ht
      rw [mem_ball_zero_iff, ht]; exact hs.2
    obtain ⟨h_decomp_14, h_second, log_height_nonneg_5, h_diff_at_11⟩ := analytic_family_properties (h_cone_fibration j) h_sub_2
    obtain ⟨coordinate_satisfies_H, hz2, hz3⟩ := scalar_invariance_and_analytic_bounds.scalar_multiple_invariance height_with_unity_prepended h_weight_bound_8 h_regularization h_intro_43 C (δ := δ) hφ h_decomp_14
      (e := fun z => exp (-t * a j z)) (fun z hz => ((analyticAt_const.mul (ha₁ j z hz))).cexp)
      (fun z _ => Complex.exp_ne_zero _) h_second
      (fun z hz => h_diag_nonneg j t h_sub_2 z (ball_subset_closedBall hz) (iterated_filter_mem z hz))
    have coord_satisfies_h := coordinate_satisfies_H x ⟨exp (h_complexity_nn 0) * c₀, by rw [log_height_nonneg_5]; simp only [X₁, hc₀, smul_smul]⟩
    have hg := defect_bound_2 _ coord_satisfies_h
    simp only [kahler_pair.modified_energy_functional] at hg
    have e2 : C.weighted_log_integral δ φ (fun z => exp (-t * a j z) • Y j t z) = C.weighted_log_integral δ φ (Y j t) := hz2
    have phi_preserves_sum_condition : normalized_schur_complement ((fun z => exp (-t * a j z) • Y j t z) 0) (deriv (fun z => exp (-t * a j z) • Y j t z) 0) =
        normalized_schur_complement (X₁ 0) (deriv X₁ 0 + t • w j 0) := by
      rw [show (fun z => exp (-t * a j z) • Y j t z) 0 = exp (-t * a j 0) • Y j t 0 from rfl, hz3, log_height_nonneg_5, h_diff_at_11,
        deriv_norm_bound j]
    rw [e2, phi_preserves_sum_condition] at hg
    simpa [kahler_pair.modified_energy_functional] using hg
  have h_circle_avg := scalar_invariance_and_analytic_bounds.circle_average_bound_scalar_invariance_and_analytic_bounds height_with_unity_prepended C (δ := δ) hφ h_analytic_on (b := fun z j => w j z)
    (fun z hz => analyticAt_pi_iff.2 fun j => hwa j z hz) in_weighted_finsupp (fun z hz => (h_lin_indep_5 z hz).1)
  have fourier_parity := quantity_nonneg X₁
  have h_etale_field : ∑ j, cone_integral_curvature X₁ (fun z => z • w j z) (a j) ≤ (2 * n + 1) * max A₀ 0 * (1 + winding_number_integral X₁) := by
    have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ha₃ j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hF : ∑ j, ∫ z in ball (0 : ℂ) 1, quadratic_defect (fun t => normalized_schur_complement (X₁ t) (t • w j t)) z 1 ≤ A₀ * (1 + winding_number_integral X₁) :=
      hbF
    nlinarith [mul_le_mul_of_nonneg_right le_max_left_2 (by linarith : (0:ℝ) ≤ 1 + winding_number_integral X₁), mul_nonneg hA₁ fourier_parity]
  have hS := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => reduce_polynomial_identity_to_S j)
  have hsplit : ∑ j, (Real.circleAverage (fun z => C.eval_2 δ φ (X₁ z) (z • w j z)) 0 1 + 2 * η' +
      ε * (cone_integral_curvature X₁ (fun z => z • w j z) (a j) + η')) =
      ∑ j, Real.circleAverage (fun z => C.eval_2 δ φ (X₁ z) (z • w j z)) 0 1 +
        ε * ∑ j, cone_integral_curvature X₁ (fun z => z • w j z) (a j) + n * ((2 + ε) * η') := by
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
  have corollary_Q : C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 (X₁ 0) (b 0) := h_b_in_ideal 0 h_val_bound_12
  have hfr : C.matrix_submodule_retraction (X₁ 0) (Fin.cons (X₁ 0) fun j => w j 0) :=
    ((h_intro_43 N n C.toPair (X₁ 0) (in_weighted_finsupp 0 h_val_bound_12)).2.1 (b 0) corollary_Q).2.1 (iterated_filter_mem 0 (by simp))
  have hg0 : 0 < quadratic_form_entry (Fin.cons (X₁ 0) (fun j => w j 0) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) :=
    ((h_weight_bound_8 N (n + 1)).1 _).2.1.2 hfr.2.2
  have coeff_eval_eq : 0 < quadratic_form_entry (C.eval_variable_type (X₁ 0) (b 0)) := ((h_weight_bound_8 C.P (n + 1)).1 _).2.1.2 corollary_Q.2
  have hc : c₀ ≠ 0 := by
    rintro rfl
    exact (hXC 0 h_val_bound_12).1 (by rw [hc₀, zero_smul])
  have hα : X₁ 0 = (exp (h_complexity_nn 0) * c₀) • x := by simp only [X₁, hc₀, smul_smul]
  have matrix_identity_2 : C.degree_subtract_image_bound (X₁ 0) v := by
    rw [hα]; exact pair_condition_scalar_invariant hvol (mul_ne_zero (Complex.exp_ne_zero _) hc)
  have quadratic_form_real_part_nonnegativity : 0 < squared_norm_vector (X₁ 0) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h_nonzero_12 0 h_val_bound_12)
    unfold squared_norm_vector
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
      (Finset.single_le_sum (f := fun j => ‖X₁ 0 j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hV := matrix_identity_2 (b 0)
  have log_measure_bound : Real.log (quadratic_form_entry (C.eval_variable_type (X₁ 0) (b 0))) ≤
      v + ((n + 1) * C.k : ℕ) * Real.log (squared_norm_vector (X₁ 0)) +
        Real.log (quadratic_form_entry (Fin.cons (X₁ 0) (fun j => w j 0) : Fin (n + 1) → complex_vector_main_multivariable_approximation N)) := by
    have := Real.log_le_log coeff_eval_eq hV
    rwa [Real.log_mul (by positivity) hg0.ne', Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_pow] at this
  have h_extra_40 := volume_sum_log_inequality h_weight_bound_8 (h_nonzero_12 0 h_val_bound_12) hg0
  have ideal_restriction_norm_bound := scalar_invariance_and_analytic_bounds.schur_convexity_bound height_with_unity_prepended C hφ h_analytic_on hba h_b_in_ideal (fun z hz => ⟨h_sphere_subset z hz, (h_lin_indep_5 z hz).2.2⟩)
  have hcmp := scalar_invariance_and_analytic_bounds.potential_monotone_in_delta height_with_unity_prepended h_weight_bound_8 h_intro_var_59 C hδ hφ h_analytic_on in_weighted_finsupp
  have h_phi_eval_eq : φ (X₁ 0) = φ x := by
    rw [hα]
    exact hφ.2 _ _ (mul_ne_zero (Complex.exp_ne_zero _) hc)
  have h2 : C.weighted_log_integral δ φ X₁ = C.weighted_log_integral δ φ X := h_scalar_inv
  rw [h_phi_eval_eq] at ideal_restriction_norm_bound
  have hk : ((((n + 1) * C.k : ℕ) : ℝ)) = (n + 1) * C.k := by push_cast; ring
  rw [hk] at log_measure_bound
  have hfin : (n : ℝ) - ∑ j, normalized_schur_complement (X₁ 0) (w j 0) ≤ φ x + C.weighted_log_integral δ φ X + v := by
    linarith [h_extra_40, ideal_restriction_norm_bound, hcmp, h2, log_measure_bound]
  linarith [hS, h_circle_avg, h_mul_le_mul, h_mul_le_mul_9, n_mul_bound, hfin]

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain
