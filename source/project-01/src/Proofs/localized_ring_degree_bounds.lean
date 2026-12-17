module
public import Proofs.gaussian_theta_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

theorem zero_element_has_degree_zero_in_localized_ring (d : ℕ) : is_polynomial_of_degree d (0 : localized_ring_gaussian_theta_transformations g) :=
  ⟨0, fun x => by
    show (0 : ℂ) = _
    simp⟩

theorem is_polynomial_of_degree.add {d : ℕ} {F G : localized_ring_gaussian_theta_transformations g} (hF : is_polynomial_of_degree d F) (hG : is_polynomial_of_degree d G) :
    is_polynomial_of_degree d (F + G) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨f', hf'⟩ := hG
  refine ⟨fun τ => f τ + f' τ, fun x => ?_⟩
  show F.1 x + G.1 x = _
  rw [hf, hf']
  ring

theorem is_polynomial_of_degree.mul {d e : ℕ} {F G : localized_ring_gaussian_theta_transformations g} (hF : is_polynomial_of_degree d F) (hG : is_polynomial_of_degree e G) :
    is_polynomial_of_degree (d + e) (F * G) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨f', hf'⟩ := hG
  refine ⟨fun τ => f τ * f' τ, fun x => ?_⟩
  show F.1 x * G.1 x = _
  rw [hf, hf', pow_add]
  ring

theorem is_polynomial_of_degree.smul {d : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : is_polynomial_of_degree d F) (c : ℂ) :
    is_polynomial_of_degree d (c • F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => c * f τ, fun x => ?_⟩
  show c * F.1 x = _
  rw [hf]
  ring

theorem degree_algebraMap_eq_zero (c : ℂ) : is_polynomial_of_degree 0 (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) c) := by
  refine ⟨fun _ => c, fun x => ?_⟩
  show c = _
  rw [pow_zero, one_mul]

theorem degree_one_eq_one : is_polynomial_of_degree 1 (scalar_at_none g) := by
  refine ⟨fun _ => 1, fun x => ?_⟩
  show x.1 none = _
  rw [pow_one, mul_one]

theorem degree_of_generator (M : ℕ) (c : derivation_rank_kernel_structure g M) : is_polynomial_of_degree 1 (theta_series_with_characteristic M c) := by
  refine ⟨fun τ => theta_series_zero_linear_term M τ c, fun x => ?_⟩
  rw [eval_of_single_coefficient, pow_one]

theorem degree_of_relation_element (M : ℕ) (E : Fin g → derivation_rank_kernel_structure g M) :
    is_polynomial_of_degree (g + 2) (frame_determinant_element M E) := by
  exact ⟨fun τ => determinant_of_column_matrix M τ E, eval_of_family_construction_gaussian_theta_transformations M E⟩

private def evaluation_map_sends_none_to_kappa_and_some_to_one (κ : ℂ) : extended_domain_as_option g → ℂ := fun o => o.elim κ fun _ => 1

private theorem homogeneous_function_scaling {d : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : is_polynomial_of_degree d F) (κ : ℂ) {z : extended_domain_as_option g → ℂ}
    (hz : z ∈ invertible_matrix_opens g) :
    smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension F (evaluation_map_sends_none_to_kappa_and_some_to_one κ * z) = κ ^ d * smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension F z := by
  obtain ⟨f, hf⟩ := hF
  have hm : matrix_from_extended_function (evaluation_map_sends_none_to_kappa_and_some_to_one κ * z) = matrix_from_extended_function z := by
    simp [matrix_from_extended_function, evaluation_map_sends_none_to_kappa_and_some_to_one]
  have hz' : evaluation_map_sends_none_to_kappa_and_some_to_one κ * z ∈ invertible_matrix_opens g := by
    show symmetric_positive_definite_complex_matrix (matrix_from_extended_function (evaluation_map_sends_none_to_kappa_and_some_to_one κ * z))
    rw [hm]
    exact hz
  rw [smooth_function_subalgebra_ring_localization_derivation.extend_coe_x F ⟨_, hz'⟩ |>.trans (hf _), smooth_function_subalgebra_ring_localization_derivation.extend_coe_x F ⟨_, hz⟩ |>.trans (hf _)]
  simp only [hm, Pi.mul_apply, evaluation_map_sends_none_to_kappa_and_some_to_one, Option.elim_none, mul_pow]
  ring

private theorem homogeneous_function_scaled_argument {d : ℕ} {F : localized_ring_gaussian_theta_transformations g} (hF : is_polynomial_of_degree d F) {κ : ℂ} (hκ : κ ≠ 0)
    (x y : invertible_matrix_opens g) (hxy : ∀ o, x.1 o = evaluation_map_sends_none_to_kappa_and_some_to_one κ o * y.1 o) (t : extended_domain_as_option g) :
    (smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) F).1 x =
      κ ^ d * ((evaluation_map_sends_none_to_kappa_and_some_to_one κ t)⁻¹ * (smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) F).1 y) := by
  classical
  have hw : evaluation_map_sends_none_to_kappa_and_some_to_one κ t ≠ 0 := by
    cases t with
    | none => exact hκ
    | some p => exact one_ne_zero
  set v : extended_domain_as_option g → ℂ := (evaluation_map_sends_none_to_kappa_and_some_to_one κ t)⁻¹ • Pi.single t 1 with v_def_2
  have has_deriv_at_smul_single : ∀ u : ℂ, x.1 + u • Pi.single t 1 = evaluation_map_sends_none_to_kappa_and_some_to_one κ * (y.1 + u • v) := by
    intro u
    funext o
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, v_def_2, smul_eq_mul, hxy o]
    by_cases ho : o = t
    · subst ho
      simp only [Pi.single_eq_same]
      field_simp
    · simp [Pi.single_eq_of_ne ho]
  have hl : HasDerivAt (fun u : ℂ => y.1 + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y.1
  have hE : HasFDerivAt (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension F) (fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension F) y.1) (y.1 + (0 : ℂ) • v) := by
    rw [zero_smul, add_zero]
    exact (smooth_function_subalgebra_ring_localization_derivation.extend_differentiable F y.2).hasFDerivAt
  have h1 := (hE.comp_hasDerivAt (0 : ℂ) hl).const_mul (κ ^ d)
  have hU : (fun u : ℂ => y.1 + u • v) ⁻¹' (invertible_matrix_opens g : Set (extended_domain_as_option g → ℂ)) ∈ nhds (0 : ℂ) := by
    refine hl.continuousAt.preimage_mem_nhds ?_
    rw [zero_smul, add_zero]
    exact (invertible_matrix_opens g).isOpen.mem_nhds y.2
  refine smooth_function_subalgebra_ring_localization_derivation.directional_derivative_via_has_deriv_at _ F (F := smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension F)
    (fun z => (smooth_function_subalgebra_ring_localization_derivation.extend_coe_x F z).symm) x ?_
  rw [smooth_function_subalgebra_ring_localization_derivation.derivation_apply_eq_underlying_map]
  have complex_sign_to_zmod2 : fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension F) y.1 v =
      (evaluation_map_sends_none_to_kappa_and_some_to_one κ t)⁻¹ * fderiv ℂ (smooth_function_subalgebra_ring_localization_derivation.embedding_difference_extension F) y.1 (Pi.single t 1) := by
    rw [v_def_2, map_smul, smul_eq_mul]
  rw [← complex_sign_to_zmod2]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hU] with u hu
  simp only [Function.comp_apply]
  rw [has_deriv_at_smul_single u, homogeneous_function_scaling hF κ hu]

private theorem multi_homogeneous_scaling {F : extended_domain_as_option g → localized_ring_gaussian_theta_transformations g} {d : extended_domain_as_option g → ℕ}
    (h : ∀ s, is_polynomial_of_degree (d s) (F s)) {κ : ℂ} (hκ : κ ≠ 0) (x y : invertible_matrix_opens g)
    (hxy : ∀ o, x.1 o = evaluation_map_sends_none_to_kappa_and_some_to_one κ o * y.1 o) :
    (smooth_function_subalgebra_ring_localization_derivation.det_ratio_def F).1 x = κ ^ (∑ s, d s) * κ⁻¹ * (smooth_function_subalgebra_ring_localization_derivation.det_ratio_def F).1 y := by
  have complex_sign_to_zmod2 : ∀ z : invertible_matrix_opens g, (smooth_function_subalgebra_ring_localization_derivation.det_ratio_def F).1 z =
      (Matrix.of fun s t => (smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (F s)).1 z).det := fun z =>
    (RingHom.map_det (smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring z).toRingHom _).trans rfl
  have hA : (Matrix.of fun s t => (smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (F s)).1 x) =
      Matrix.of fun s t => κ ^ d s * (Matrix.of fun s t => (evaluation_map_sends_none_to_kappa_and_some_to_one κ t)⁻¹ *
        (smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (F s)).1 y) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, homogeneous_function_scaled_argument (h s) hκ x y hxy t]
  have hB := Matrix.det_mul_row (fun t => (evaluation_map_sends_none_to_kappa_and_some_to_one κ t)⁻¹)
    (Matrix.of fun s t => (smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (F s)).1 y)
  simp only [Matrix.of_apply] at hB
  rw [complex_sign_to_zmod2, complex_sign_to_zmod2, hA, Matrix.det_mul_column, hB, Finset.prod_pow_eq_pow_sum, Fintype.prod_option]
  simp [evaluation_map_sends_none_to_kappa_and_some_to_one]
  ring

theorem composite_homogeneity_degree_bound {F : extended_domain_as_option g → localized_ring_gaussian_theta_transformations g} {d : extended_domain_as_option g → ℕ}
    (h : ∀ s, is_polynomial_of_degree (d s) (F s)) : is_polynomial_of_degree (∑ s, d s + 2 * g + 2) (residue_integral_transform F) := by
  classical
  have h2 : (2 * (Real.pi : ℂ) * I) ^ Fintype.card (upper_triangle_indices g) ≠ 0 :=
    pow_ne_zero _ Complex.two_pi_I_ne_zero
  refine ⟨fun τ => if hτ : ∃ y : invertible_matrix_opens g, matrix_from_extended_function y.1 = τ ∧ y.1 none = 1 then
    ((2 * Real.pi * I) ^ Fintype.card (upper_triangle_indices g))⁻¹ * (smooth_function_subalgebra_ring_localization_derivation.det_ratio_def F).1 hτ.choose else 0,
    fun x => ?_⟩
  have hx : symmetric_positive_definite_complex_matrix (matrix_from_extended_function x.1) := x.2
  have ratio_le_sum_cross : ∀ G : localized_ring_gaussian_theta_transformations g, G.1 x = smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x G := fun _ => rfl
  have hκ : smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring x (scalar_at_none g) = x.1 none := rfl
  rw [ratio_le_sum_cross, residue_integral_transform, map_smul, map_mul, map_pow, hκ, ← ratio_le_sum_cross, smul_eq_mul]
  by_cases h0 : x.1 none = 0
  · rw [h0, zero_pow (by omega), zero_pow (by omega)]
    simp
  have hτ : ∃ y : invertible_matrix_opens g, matrix_from_extended_function y.1 = matrix_from_extended_function x.1 ∧ y.1 none = 1 := extend_invertible_matrix hx 1
  dsimp only
  simp only [hτ, ↓reduceDIte]
  obtain ⟨hy, hy1⟩ := hτ.choose_spec
  rw [multi_homogeneous_scaling h h0 x hτ.choose fun o => ?_]
  · rw [show 2 * g + 3 = 2 * g + 2 + 1 by ring, pow_succ, add_assoc, pow_add]
    field_simp
    ring
  cases o with
  | none => simp [hy1, evaluation_map_sends_none_to_kappa_and_some_to_one]
  | some p =>
    have := congrFun (symmetric_matrix_construction_injective hy) p
    show x.1 (some p) = 1 * _
    rw [one_mul]
    exact this.symm

theorem sum_zero_implies_each_zero {D : ℕ} {G : ℕ → localized_ring_gaussian_theta_transformations g} (h : ∀ d, is_polynomial_of_degree d (G d))
    (hs : ∑ d ∈ Finset.range D, G d = 0) : ∀ d < D, G d = 0 := by
  classical
  choose f hf using h
  intro d hd
  refine Subtype.ext (funext fun x => ?_)
  have hx : symmetric_positive_definite_complex_matrix (matrix_from_extended_function x.1) := x.2
  have hP : ∀ κ : ℂ, (∑ e ∈ Finset.range D, Polynomial.C (f e (matrix_from_extended_function x.1)) * Polynomial.X ^ e).eval κ =
      (0 : Polynomial ℂ).eval κ := by
    intro κ
    obtain ⟨z, hz, h_invertible_ext_2⟩ := extend_invertible_matrix hx κ
    have log_height_upper_bound_height_bounds_and_monotonicity := congrArg (fun F : localized_ring_gaussian_theta_transformations g => smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring z F) hs
    simp only [map_sum, map_zero] at log_height_upper_bound_height_bounds_and_monotonicity
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum, ← log_height_upper_bound_height_bounds_and_monotonicity]
    refine Finset.sum_congr rfl fun e _ => ?_
    show _ = (G e).1 z
    rw [hf e z, hz, h_invertible_ext_2]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hP0 := Polynomial.funext hP
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff d) hP0
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
    Finset.sum_ite_eq, Finset.mem_range, hd, ite_true] at hc
  rw [hf d x, hc, mul_zero]
  rfl

end bounded_height_framework_2.gaussian_theta_transformations
