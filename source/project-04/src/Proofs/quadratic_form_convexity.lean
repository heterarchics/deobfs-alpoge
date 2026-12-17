import Proofs.cone_bound_implication_chain

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.quadratic_form_defect_bounds

open bounded_height_framework.main_multivariable_approximation bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

variable {N n : ℕ}

private lemma cone_squared_norm_nonnegativity (v : complex_vector_main_multivariable_approximation N) : 0 ≤ squared_norm_sum_main_multivariable_approximation v := Finset.sum_nonneg fun i _ => by positivity

private lemma norm_sq_smul_norm_sq_properties_and_scaling (c : ℂ) (v : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (c • v) = ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v := by
  simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma quadratic_form_eq_inner_product (y : complex_vector_main_multivariable_approximation N) : star y ⬝ᵥ y = (squared_norm_sum_main_multivariable_approximation y : ℂ) := by
  simp only [dotProduct, Pi.star_apply, squared_norm_sum_main_multivariable_approximation, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

private lemma norm_pos_on_sphere {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma norm_squared_upper_bound_norm_integral_bounds_2 (u : complex_vector_main_multivariable_approximation N) : ‖u‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation u := by
  have h : ‖u‖ ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation u) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    (le_abs_self _).trans (Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)))
  calc ‖u‖ ^ 2 ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation u) ^ 2 := by gcongr
    _ = squared_norm_sum_main_multivariable_approximation u := Real.sq_sqrt (cone_squared_norm_nonnegativity u)

private lemma second_fderiv_remainder_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E) :
    |complex_hessian_quadratic_form_main_multivariable_approximation f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 / 2 := by
  have h1 := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ v v
  have h2 := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ (I • v) (I • v)
  rw [norm_smul, Complex.norm_I, one_mul] at h2
  rw [Real.norm_eq_abs] at h1 h2
  have h3 := abs_add_le (fderiv ℝ (fderiv ℝ f) y v v) (fderiv ℝ (fderiv ℝ f) y (I • v) (I • v))
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith

private lemma local_congruence_quadratic_defect_and_norm_estimates {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (h : f =ᶠ[𝓝 y] g) (v : E) : complex_hessian_quadratic_form_main_multivariable_approximation f y v = complex_hessian_quadratic_form_main_multivariable_approximation g y v := by
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  rw [h.fderiv.fderiv_eq]

private lemma potential_c2_on_sphere {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 φ y :=
  (hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)

private lemma remainder_invariant_along_ray (hL : second_derivative_axioms) {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0)
    (V : complex_vector_main_multivariable_approximation N) (a : ℂ) : complex_hessian_quadratic_form_main_multivariable_approximation φ y (V + a • y) = complex_hessian_quadratic_form_main_multivariable_approximation φ y V := by
  let g : ℂ × complex_vector_main_multivariable_approximation N → complex_vector_main_multivariable_approximation N := fun p => (1 + p.1) • p.2
  have hg : HasFDerivAt g ((1 + (0 : ℂ)) • ContinuousLinearMap.snd ℂ ℂ (complex_vector_main_multivariable_approximation N) +
      (ContinuousLinearMap.fst ℂ ℂ (complex_vector_main_multivariable_approximation N)).smulRight y) ((0 : ℂ), y) :=
    ((hasFDerivAt_const (1 : ℂ) ((0 : ℂ), y)).add hasFDerivAt_fst).smul hasFDerivAt_snd |>.congr_fderiv
      (by ext <;> simp)
  have hga : AnalyticAt ℂ g ((0 : ℂ), y) := (analyticAt_const.add analyticAt_fst).smul analyticAt_snd
  have heq : φ ∘ g =ᶠ[𝓝 ((0 : ℂ), y)] φ ∘ Prod.snd := by
    have hc : Continuous fun p : ℂ × complex_vector_main_multivariable_approximation N => 1 + p.1 := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (by simp : (1 : ℂ) + ((0 : ℂ), y).1 ≠ 0)] with p hp
    exact hφ.2 _ _ hp
  have hgy : g ((0 : ℂ), y) = y := by simp [g]
  have h1 := hL.2.1 (ℂ × complex_vector_main_multivariable_approximation N) (complex_vector_main_multivariable_approximation N) φ g ((0 : ℂ), y) (a, V) (by rw [hgy]; exact potential_c2_on_sphere hφ hy) hga
  have h2 := hL.2.1 (ℂ × complex_vector_main_multivariable_approximation N) (complex_vector_main_multivariable_approximation N) φ Prod.snd ((0 : ℂ), y) (a, V) (potential_c2_on_sphere hφ hy)
    analyticAt_snd
  rw [local_congruence_quadratic_defect_and_norm_estimates heq, h2, hg.fderiv, hgy] at h1
  simpa [fderiv_snd] using h1.symm

private lemma remainder_scaling_invariance (hL : second_derivative_axioms) {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (V : complex_vector_main_multivariable_approximation N) : complex_hessian_quadratic_form_main_multivariable_approximation φ (c • y) (c • V) = complex_hessian_quadratic_form_main_multivariable_approximation φ y V := by
  have hcomp : φ ∘ (fun z : complex_vector_main_multivariable_approximation N => c • z) = φ := funext fun z => hφ.2 c z hc
  have hd : HasFDerivAt (fun z : complex_vector_main_multivariable_approximation N => c • z) (c • ContinuousLinearMap.id ℂ (complex_vector_main_multivariable_approximation N)) y :=
    (hasFDerivAt_id y).const_smul c
  have h := hL.2.1 (complex_vector_main_multivariable_approximation N) (complex_vector_main_multivariable_approximation N) φ (fun z => c • z) y V
    (potential_c2_on_sphere hφ (smul_ne_zero hc hy)) (by fun_prop)
  rw [hcomp, hd.fderiv] at h
  simpa using h.symm

private lemma quadratic_form_kernel_invariance {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian) {y : complex_vector_main_multivariable_approximation N}
    (y_is_n_smul_x : M.mulVec y = 0) (V : complex_vector_main_multivariable_approximation N) (a : ℂ) : product_upper_set M (V + a • y) = product_upper_set M V := by
  have h1 : Matrix.vecMul (star y) M = 0 := by
    have := congrArg star y_is_n_smul_x
    rwa [Matrix.star_mulVec, hM.eq, star_zero] at this
  unfold product_upper_set
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, y_is_n_smul_x, smul_zero, add_zero, star_add, add_dotProduct, star_smul,
    smul_dotProduct, Matrix.dotProduct_mulVec (star y) M V, h1, zero_dotProduct, smul_zero, add_zero]

private lemma hermitian_form_scalar_mul (M : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) (V : complex_vector_main_multivariable_approximation N) :
    product_upper_set M (c • V) = ‖c‖ ^ 2 * product_upper_set M V := by
  unfold product_upper_set
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

private lemma quadratic_form_matrix_scalar_mult (M : Matrix (Fin N) (Fin N) ℂ) (r : ℝ) (V : complex_vector_main_multivariable_approximation N) :
    product_upper_set (r • M) V = r * product_upper_set M V := by
  unfold product_upper_set
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]

private lemma quadratic_form_conformal_invariance (C : kahler_pair N n) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) {c : ℂ} (hc : c ≠ 0)
    (V : complex_vector_main_multivariable_approximation N) : product_upper_set (Matrix.of (C.gauss_sum_quadratic (c • y))) (c • V) = product_upper_set (Matrix.of (C.gauss_sum_quadratic y)) V := by
  rw [hermitian_form_scalar_mul, (C.valuation_membership_property_perturbed_var_map_bounds.2.1 y hy).2.2 c hc]
  change _ = product_upper_set ((‖c‖ ^ 2 : ℝ) • Matrix.of (C.gauss_sum_quadratic (c • y))) V
  rw [quadratic_form_matrix_scalar_mult]

private lemma quadratic_form_triangle_bound (M : Matrix (Fin N) (Fin N) ℂ) (u : complex_vector_main_multivariable_approximation N) :
    |product_upper_set M u| ≤ (∑ i, ∑ j, ‖M i j‖) * squared_norm_sum_main_multivariable_approximation u := by
  have hs : 0 ≤ ∑ i, ∑ j, ‖M i j‖ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  calc |product_upper_set M u| ≤ ‖star u ⬝ᵥ M.mulVec u‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ∑ j, ‖M i j‖ * ‖u‖ ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_star]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        have h1 := norm_le_pi_norm u i
        have h2 := norm_le_pi_norm u j
        have h3 : ‖u i‖ * ‖u j‖ ≤ ‖u‖ ^ 2 := by
          rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
        nlinarith [norm_nonneg (u i), norm_nonneg (u j), norm_nonneg (M i j)]
    _ = (∑ i, ∑ j, ‖M i j‖) * ‖u‖ ^ 2 := by simp only [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_squared_upper_bound_norm_integral_bounds_2 u) hs

theorem convex_function_scale_invariance (hL : second_derivative_axioms) (h_weight_bound_6 : weight_bound_properties) (C : kahler_pair N n) (δ : ℝ) {φ : complex_vector_main_multivariable_approximation N → ℝ}
    (hφ : smooth_scale_invariant φ) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) (V : complex_vector_main_multivariable_approximation N) {c : ℂ} (hc : c ≠ 0) (a : ℂ) :
    C.submodule_x δ φ (c • y) (c • V + a • y) = C.submodule_x δ φ y V := by
  have hy0 : y ≠ 0 := hy.1
  have main_result_instance_witt_vector_weight_filtration : c • V + a • y = c • (V + (a / c) • y) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ a hc]
  have hK := C.valuation_membership_property_perturbed_var_map_bounds.2.1 y hy
  unfold kahler_pair.submodule_x
  rw [(((h_weight_bound_6 N 0).2 y hy0).2 V).2.2.2 c a hc, main_result_instance_witt_vector_weight_filtration, quadratic_form_conformal_invariance C hy hc, quadratic_form_kernel_invariance hK.1.1 hK.2.1,
    remainder_scaling_invariance hL hφ hy0 hc, remainder_invariant_along_ray hL hφ hy0]

private lemma exists_normalized_decomposition (hL : second_derivative_axioms) (h_weight_bound_6 : weight_bound_properties) (h_regularization : cone_regularization_property) (C : kahler_pair N n)
    {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) (V : complex_vector_main_multivariable_approximation N) :
    ∃ y₀ ∈ {x ∈ C.cone_set | squared_norm_sum_main_multivariable_approximation x = 1}, ∃ u : complex_vector_main_multivariable_approximation N, squared_norm_sum_main_multivariable_approximation u = normalized_schur_complement y V ∧ φ y = φ y₀ ∧
      product_upper_set (Matrix.of (C.gauss_sum_quadratic y)) V = product_upper_set (Matrix.of (C.gauss_sum_quadratic y₀)) u ∧ complex_hessian_quadratic_form_main_multivariable_approximation φ y V = complex_hessian_quadratic_form_main_multivariable_approximation φ y₀ u := by
  have hy0 : y ≠ 0 := hy.1
  have hpos := norm_pos_on_sphere hy0
  obtain ⟨r, finrank_pos_6, norm_inv_two_real_le_one⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = squared_norm_sum_main_multivariable_approximation y :=
    ⟨Real.sqrt (squared_norm_sum_main_multivariable_approximation y), Real.sqrt_pos.2 hpos, Real.sq_sqrt hpos.le⟩
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast finrank_pos_6.ne'
  have h_entropy_bound_8 : (r : ℂ)⁻¹ ≠ 0 := inv_ne_zero hrc
  have hnc : (squared_norm_sum_main_multivariable_approximation y : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  set y₀ := (r : ℂ)⁻¹ • y with h_y0_def
  have h_eval_pair : y = (r : ℂ) • y₀ := by rw [h_y0_def, smul_smul, mul_inv_cancel₀ hrc, one_smul]
  set t : ℂ := (star y ⬝ᵥ V) / (squared_norm_sum_main_multivariable_approximation y : ℂ)
  set W := V - t • y with h_span_2
  have hW : star y ⬝ᵥ W = 0 := by
    rw [h_span_2, dotProduct_sub, dotProduct_smul, quadratic_form_eq_inner_product, smul_eq_mul, div_mul_cancel₀ _ hnc, sub_self]
  have hVW : V = W + t • y := by rw [h_span_2, sub_add_cancel]
  have schur_complement_nonneg : normalized_schur_complement y V = squared_norm_sum_main_multivariable_approximation W / squared_norm_sum_main_multivariable_approximation y := by
    have h := (((h_weight_bound_6 N 0).2 y hy0).2 W).2.2.2 1 t one_ne_zero
    rw [one_smul, one_smul, ← hVW] at h
    rw [h]; unfold normalized_schur_complement; rw [hW, norm_zero]; field_simp; ring
  have hy₀ : y₀ ∈ C.cone_set := (((h_regularization N n C.toPair.toCone).2.2 y hy).1 _ h_entropy_bound_8).1
  have hK := C.valuation_membership_property_perturbed_var_map_bounds.2.1 y hy
  have hWr : W = (r : ℂ) • ((r : ℂ)⁻¹ • W) := by rw [smul_smul, mul_inv_cancel₀ hrc, one_smul]
  have hnr : ‖(r : ℂ)⁻¹‖ ^ 2 = (r ^ 2)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg finrank_pos_6.le, inv_pow]
  refine ⟨y₀, ⟨hy₀, ?_⟩, (r : ℂ)⁻¹ • W, ?_, (hφ.2 _ y h_entropy_bound_8).symm, ?_, ?_⟩
  · rw [h_y0_def, norm_sq_smul_norm_sq_properties_and_scaling, hnr, norm_inv_two_real_le_one, inv_mul_cancel₀ hpos.ne']
  · rw [norm_sq_smul_norm_sq_properties_and_scaling, hnr, norm_inv_two_real_le_one, schur_complement_nonneg, div_eq_inv_mul]
  · rw [hVW, quadratic_form_kernel_invariance hK.1.1 hK.2.1 W t]
    conv_lhs => rw [hWr, h_eval_pair]
    exact quadratic_form_conformal_invariance C hy₀ hrc _
  · rw [hVW, remainder_invariant_along_ray hL hφ hy0 W t]
    conv_lhs => rw [hWr, h_eval_pair]
    exact remainder_scaling_invariance hL hφ hy₀.1 hrc _

theorem inverse_bounded (hL : second_derivative_axioms) (h_weight_bound_6 : weight_bound_properties) (h_regularization : cone_regularization_property) (C : kahler_pair N n)
    {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) : ∃ b, ∀ y ∈ C.cone_set, |φ y| ≤ b ∧ ∀ V,
      |product_upper_set (Matrix.of (C.gauss_sum_quadratic y)) V| ≤ b * normalized_schur_complement y V ∧ |complex_hessian_quadratic_form_main_multivariable_approximation φ y V| ≤ b * normalized_schur_complement y V := by
  set S := {y ∈ C.cone_set | squared_norm_sum_main_multivariable_approximation y = 1}
  have hS : IsCompact S := (h_regularization N n C.toPair.toCone).1
  have hS0 : S ⊆ {0}ᶜ := fun y hy => hy.1.1
  obtain ⟨b₁, hb₁⟩ := hS.exists_bound_of_continuousOn (hφ.1.continuousOn.mono hS0)
  have hφ2 : ContDiffOn ℝ 2 φ {0}ᶜ := hφ.1.of_le (by simp)
  have hD : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ) y) {0}ᶜ :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen isOpen_compl_singleton).1 hφ2).2.2.continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton le_rfl
  obtain ⟨b₂, hb₂⟩ := hS.exists_bound_of_continuousOn (hD.mono hS0)
  have hKc : ContinuousOn C.gauss_sum_quadratic S := C.valuation_membership_property_perturbed_var_map_bounds.1.mono fun y hy => hy.1
  have hK : ContinuousOn (fun y => ∑ i, ∑ j, ‖C.gauss_sum_quadratic y i j‖) S :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hKc)).norm
  obtain ⟨b₃, hd3⟩ := hS.exists_bound_of_continuousOn hK
  refine ⟨max b₁ (max (b₂ / 2) b₃), fun y hy => ⟨?_, fun V => ?_⟩⟩
  · obtain ⟨y₀, hy₀, u, -, cont_diff_at_two, -, -⟩ := exists_normalized_decomposition hL h_weight_bound_6 h_regularization C hφ hy 0
    rw [cont_diff_at_two, ← Real.norm_eq_abs]
    exact (hb₁ y₀ hy₀).trans (le_max_left _ _)
  · obtain ⟨y₀, hy₀, u, hu, -, hq, hl⟩ := exists_normalized_decomposition hL h_weight_bound_6 h_regularization C hφ hy V
    have hf : 0 ≤ normalized_schur_complement y V := hu ▸ cone_squared_norm_nonnegativity u
    have h_sum_bound_4 : ∑ i, ∑ j, ‖C.gauss_sum_quadratic y₀ i j‖ ≤ b₃ := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hd3 y₀ hy₀)
    have hb2_applied := hb₂ y₀ hy₀
    have hsq := norm_squared_upper_bound_norm_integral_bounds_2 u
    rw [← hu] at hf ⊢
    refine ⟨?_, ?_⟩
    · rw [hq]
      calc |product_upper_set (Matrix.of (C.gauss_sum_quadratic y₀)) u| ≤ (∑ i, ∑ j, ‖C.gauss_sum_quadratic y₀ i j‖) * squared_norm_sum_main_multivariable_approximation u := quadratic_form_triangle_bound _ _
        _ ≤ b₃ * squared_norm_sum_main_multivariable_approximation u := mul_le_mul_of_nonneg_right h_sum_bound_4 hf
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hf
    · rw [hl]
      calc |complex_hessian_quadratic_form_main_multivariable_approximation φ y₀ u| ≤ ‖fderiv ℝ (fderiv ℝ φ) y₀‖ * ‖u‖ ^ 2 / 2 := second_fderiv_remainder_bound _ _ _
        _ ≤ b₂ / 2 * squared_norm_sum_main_multivariable_approximation u := by
            have := mul_le_mul hb2_applied hsq (sq_nonneg _) ((norm_nonneg _).trans hb2_applied)
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hf

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.quadratic_form_defect_bounds
