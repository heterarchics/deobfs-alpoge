import Proofs.viscosity_solution_equiv

noncomputable section

open Complex Filter Topology

namespace bounded_height_framework.main_multivariable_approximation

variable {n : ℕ}

private def complexify_real_bilinear_form (B : complex_vector_main_multivariable_approximation n →L[ℝ] complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) (u w : complex_vector_main_multivariable_approximation n) : ℂ :=
  ((B u w + B (I • u) (I • w) : ℝ) : ℂ) / 4 + I * ((B (I • u) w - B u (I • w) : ℝ) : ℂ) / 4

private theorem complex_scalar_decomposition_main_multivariable_approximation (c : ℂ) (u : complex_vector_main_multivariable_approximation n) :
    c • u = c.re • u + c.im • (I • u) := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  apply Complex.ext <;> simp; ring

private theorem complexify_additive_first_arg (B : complex_vector_main_multivariable_approximation n →L[ℝ] complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) (u₁ sum_problem_instance_parameters w : complex_vector_main_multivariable_approximation n) :
    complexify_real_bilinear_form B (u₁ + sum_problem_instance_parameters) w = complexify_real_bilinear_form B u₁ w + complexify_real_bilinear_form B sum_problem_instance_parameters w := by
  simp only [complexify_real_bilinear_form, smul_add, map_add, add_apply]
  push_cast; ring

private theorem complexify_additive_second_arg (B : complex_vector_main_multivariable_approximation n →L[ℝ] complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) (u w₁ w₂ : complex_vector_main_multivariable_approximation n) :
    complexify_real_bilinear_form B u (w₁ + w₂) = complexify_real_bilinear_form B u w₁ + complexify_real_bilinear_form B u w₂ := by
  simp only [complexify_real_bilinear_form, smul_add, map_add]
  push_cast; ring

private theorem sesq_form_conj_smul_left (B : complex_vector_main_multivariable_approximation n →L[ℝ] complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) (c : ℂ) (u w : complex_vector_main_multivariable_approximation n) :
    complexify_real_bilinear_form B (c • u) w = (starRingEnd ℂ) c * complexify_real_bilinear_form B u w := by
  have h1 := complex_scalar_decomposition_main_multivariable_approximation c u
  have h2 : I • (c • u) = c.re • (I • u) + (-c.im) • u := by
    rw [h1, smul_add, smul_comm I (c.re : ℝ), smul_comm I (c.im : ℝ), smul_smul, I_mul_I]
    simp [neg_smul]
  rw [complexify_real_bilinear_form, complexify_real_bilinear_form, h2, h1]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

private theorem sesq_form_conj_smul_right (B : complex_vector_main_multivariable_approximation n →L[ℝ] complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) (c : ℂ) (u w : complex_vector_main_multivariable_approximation n) :
    complexify_real_bilinear_form B u (c • w) = c * complexify_real_bilinear_form B u w := by
  have h1 := complex_scalar_decomposition_main_multivariable_approximation c w
  have h2 : I • (c • w) = c.re • (I • w) + (-c.im) • w := by
    rw [h1, smul_add, smul_comm I (c.re : ℝ), smul_comm I (c.im : ℝ), smul_smul, I_mul_I]
    simp [neg_smul]
  rw [complexify_real_bilinear_form, complexify_real_bilinear_form, h2, h1]
  simp only [map_add, map_smul, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

private theorem sesq_form_symm_conj (B : complex_vector_main_multivariable_approximation n →L[ℝ] complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) (hB : ∀ u w, B u w = B w u)
    (u w : complex_vector_main_multivariable_approximation n) : complexify_real_bilinear_form B w u = (starRingEnd ℂ) (complexify_real_bilinear_form B u w) := by
  simp only [complexify_real_bilinear_form]
  rw [hB w u, hB (I • w) (I • u), hB (I • w) u, hB w (I • u)]
  apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im] <;> simp
  ring

private theorem sesq_form_diag_matrix_repr (B : complex_vector_main_multivariable_approximation n →L[ℝ] complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) (v : complex_vector_main_multivariable_approximation n) :
    complexify_real_bilinear_form B v v = star v ⬝ᵥ (Matrix.of fun j k => complexify_real_bilinear_form B (Pi.single j 1) (Pi.single k 1)).mulVec v := by
  have boolean_component_weight : v = ∑ j, v j • (Pi.single j 1 : complex_vector_main_multivariable_approximation n) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  let L : complex_vector_main_multivariable_approximation n →+ ℂ := AddMonoidHom.mk' (fun u => complexify_real_bilinear_form B u v) (complexify_additive_first_arg B · · v)
  let R : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n →+ ℂ := fun u => AddMonoidHom.mk' (complexify_real_bilinear_form B u) (complexify_additive_second_arg B u)
  have hL : complexify_real_bilinear_form B v v = ∑ j, (starRingEnd ℂ) (v j) * complexify_real_bilinear_form B (Pi.single j 1) v := by
    change L v = _
    conv_lhs => rw [boolean_component_weight]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => sesq_form_conj_smul_left B _ _ _
  have hR : ∀ j, complexify_real_bilinear_form B (Pi.single j 1) v = ∑ k, v k * complexify_real_bilinear_form B (Pi.single j 1) (Pi.single k 1) := by
    intro j
    change R _ v = _
    conv_lhs => rw [boolean_component_weight]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => sesq_form_conj_smul_right B _ _ _
  rw [hL]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem second_derivative_hermitian_decomposition (n : ℕ) (f : complex_vector_main_multivariable_approximation n → ℝ) (y : complex_vector_main_multivariable_approximation n) (hf : ContDiffAt ℝ 2 f y) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧ ∀ v, complex_hessian_quadratic_form_main_multivariable_approximation f y v = (star v ⬝ᵥ H.mulVec v).re := by
  set B := fderiv ℝ (fderiv ℝ f) y with b_def
  have hsymm : ∀ u w, B u w = B w u := by
    have := hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
    exact fun u w => this u w
  refine ⟨Matrix.of fun j k => complexify_real_bilinear_form B (Pi.single j 1) (Pi.single k 1), ?_, fun v => ?_⟩
  · ext j k
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [sesq_form_symm_conj B hsymm]
    simp
  · rw [← sesq_form_diag_matrix_repr]
    simp [complexify_real_bilinear_form, complex_hessian_quadratic_form_main_multivariable_approximation, b_def]

private theorem second_deriv_chain_rule (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : F → ℝ) (g : E → F) (y v : E) (hf : ContDiffAt ℝ 2 f (g y)) (hg : AnalyticAt ℂ g y) :
    complex_hessian_quadratic_form_main_multivariable_approximation (f ∘ g) y v = complex_hessian_quadratic_form_main_multivariable_approximation f (g y) (fderiv ℂ g y v) := by
  have hfE : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f (g x) :=
    hg.continuousAt.eventually ((hf.eventually (by simp)).mono fun p hp =>
      hp.differentiableAt (by norm_num))
  have h_witt_in_filter : ∀ᶠ x in 𝓝 y, AnalyticAt ℂ g x := hg.eventually_analyticAt
  have hD : fderiv ℝ (f ∘ g) =ᶠ[𝓝 y] fun x =>
      (fderiv ℝ f (g x)).comp ((fderiv ℂ g x).restrictScalars ℝ) := by
    filter_upwards [hfE, h_witt_in_filter] with x hx hgx
    have hgd := hgx.differentiableAt
    rw [fderiv_comp x hx (hgd.restrictScalars ℝ), hgd.fderiv_restrictScalars ℝ]
  have hc : HasFDerivAt (fun x => fderiv ℝ f (g x))
      ((fderiv ℝ (fderiv ℝ f) (g y)).comp ((fderiv ℂ g y).restrictScalars ℝ)) y := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) (g y) :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact h1.hasFDerivAt.comp y (hg.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have hd : HasFDerivAt (fun x => (fderiv ℂ g x).restrictScalars ℝ)
      (((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℂ).comp
        (fderiv ℂ (fderiv ℂ g) y)).restrictScalars ℝ) y :=
    (((ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℂ).hasFDerivAt).comp y
      hg.fderiv.differentiableAt.hasFDerivAt).restrictScalars ℝ
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  rw [hD.fderiv_eq.trans (hc.clm_comp hd).fderiv]
  simp [smul_smul]
  ring

private theorem second_deriv_scalar_composition (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (χ : ℝ → ℝ)
    (f : E → ℝ) (y v : E) (hf : ContDiffAt ℝ 2 f y) (hχ : ContDiffAt ℝ 2 χ (f y)) :
    complex_hessian_quadratic_form_main_multivariable_approximation (χ ∘ f) y v =
      deriv χ (f y) * complex_hessian_quadratic_form_main_multivariable_approximation f y v + deriv (deriv χ) (f y) * ‖complex_anti_holomorphic_derivative (fun z => (f z : ℂ)) y v‖ ^ 2 := by
  have forall_i : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have h_eventually_diff : ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ χ (f x) :=
    hf.continuousAt.eventually ((hχ.eventually (by simp)).mono fun t ht => ht.differentiableAt (by norm_num))
  have heq : fderiv ℝ (χ ∘ f) =ᶠ[𝓝 y] fun x => deriv χ (f x) • fderiv ℝ f x := by
    filter_upwards [forall_i, h_eventually_diff] with x hx hx'
    exact (hx'.hasDerivAt.comp_hasFDerivAt x hx.hasFDerivAt).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have deriv_diff_at : DifferentiableAt ℝ (deriv χ) (f y) := by
    have h1 := (hχ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact h1.clm_apply (differentiableAt_const (1 : ℝ))
  have hc : HasFDerivAt (fun x => deriv χ (f x)) (deriv (deriv χ) (f y) • fderiv ℝ f y) y :=
    deriv_diff_at.hasDerivAt.comp_hasFDerivAt y (hf.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : fderiv ℝ (fderiv ℝ (χ ∘ f)) y = deriv χ (f y) • fderiv ℝ (fderiv ℝ f) y +
      (deriv (deriv χ) (f y) • fderiv ℝ f y).smulRight (fderiv ℝ f y) := by
    rw [heq.fderiv_eq]
    exact (hc.smul hd.hasFDerivAt).fderiv
  have h_deriv_formula : fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) :=
    (ofRealCLM.hasFDerivAt.comp y (hf.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hn : ‖complex_anti_holomorphic_derivative (fun z => (f z : ℂ)) y v‖ ^ 2 =
      ((fderiv ℝ f y v) ^ 2 + (fderiv ℝ f y (I • v)) ^ 2) / 4 := by
    rw [complex_anti_holomorphic_derivative, h_deriv_formula, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [hn, complex_hessian_quadratic_form_main_multivariable_approximation, complex_hessian_quadratic_form_main_multivariable_approximation, h2]
  simp
  ring

private def norm_sq_fderiv (n : ℕ) : complex_vector_main_multivariable_approximation n →L[ℝ] complex_vector_main_multivariable_approximation n →L[ℝ] ℝ :=
  ∑ i : Fin n, (2 : ℝ) • ((ContinuousLinearMap.compL ℝ (complex_vector_main_multivariable_approximation n) ℂ ℝ).flip
    (ContinuousLinearMap.proj (R := ℝ) i)).comp ((innerSL ℝ (E := ℂ)).comp (ContinuousLinearMap.proj (R := ℝ) i))

private theorem norm_sq_fderiv_eval (n : ℕ) (y v : complex_vector_main_multivariable_approximation n) :
    norm_sq_fderiv n y v = ∑ i, 2 * inner ℝ (y i) (v i) := by
  simp [norm_sq_fderiv]

private theorem norm_sq_has_frechet_deriv (n : ℕ) (y : complex_vector_main_multivariable_approximation n) : HasFDerivAt squared_norm_sum_main_multivariable_approximation (norm_sq_fderiv n y) y := by
  have h : HasFDerivAt (fun z : complex_vector_main_multivariable_approximation n => ∑ i, ‖z i‖ ^ 2)
      (∑ i : Fin n, (2 • innerSL ℝ (y i)).comp (ContinuousLinearMap.proj (R := ℝ) i)) y :=
    HasFDerivAt.fun_sum fun i _ => by
      have := (hasStrictFDerivAt_norm_sq (y i)).hasFDerivAt.comp y
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).hasFDerivAt
      exact this
  refine (show HasFDerivAt squared_norm_sum_main_multivariable_approximation _ y from h).congr_fderiv ?_
  ext v
  simp [norm_sq_fderiv, mul_add]

private theorem norm_sq_second_deriv_pair (n : ℕ) (y v : complex_vector_main_multivariable_approximation n) :
    complex_hessian_quadratic_form_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation y v = squared_norm_sum_main_multivariable_approximation v ∧ complex_anti_holomorphic_derivative (fun z => (squared_norm_sum_main_multivariable_approximation z : ℂ)) y v = star y ⬝ᵥ v := by
  have hd : fderiv ℝ squared_norm_sum_main_multivariable_approximation = norm_sq_fderiv n := funext fun z => (norm_sq_has_frechet_deriv n z).fderiv
  constructor
  · rw [complex_hessian_quadratic_form_main_multivariable_approximation, hd, ContinuousLinearMap.fderiv, norm_sq_fderiv_eval, norm_sq_fderiv_eval, squared_norm_sum_main_multivariable_approximation]
    simp only [real_inner_self_eq_norm_sq, Pi.smul_apply, smul_eq_mul, norm_mul, norm_I, one_mul]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · have hc : fderiv ℝ (fun z => (squared_norm_sum_main_multivariable_approximation z : ℂ)) y = ofRealCLM.comp (norm_sq_fderiv n y) :=
      (ofRealCLM.hasFDerivAt.comp y (norm_sq_has_frechet_deriv n y)).fderiv
    rw [complex_anti_holomorphic_derivative, hc]
    simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply, norm_sq_fderiv_eval, dotProduct,
      Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.inner, RCLike.star_def]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply Complex.ext <;> simp <;> ring

theorem second_derivative_axioms_holds : second_derivative_axioms :=
  ⟨second_derivative_hermitian_decomposition, second_deriv_chain_rule, second_deriv_scalar_composition, norm_sq_second_deriv_pair⟩

end bounded_height_framework.main_multivariable_approximation
