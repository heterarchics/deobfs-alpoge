import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation

variable {N n : ℕ}

private lemma second_derivative_additive_linearity {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E} (a : ℝ)
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => f z + a * h z) y v = complex_hessian_quadratic_form_main_multivariable_approximation f y v + a * complex_hessian_quadratic_form_main_multivariable_approximation h y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have norm_le_one_2 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ h z :=
    (hh.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun z => f z + a * h z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + a • fderiv ℝ h z := by
    filter_upwards [hf1, norm_le_one_2] with z hfz h_diff
    rw [fderiv_fun_add hfz (h_diff.const_mul a), fderiv_const_mul h_diff]
  have bilinear_form_action_on_basis : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h_is_unit_diff : DifferentiableAt ℝ (fderiv ℝ h) y :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have diff_at_smul : DifferentiableAt ℝ (fun z => a • fderiv ℝ h z) y := h_is_unit_diff.const_smul a
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  rw [heq.fderiv_eq, fderiv_fun_add bilinear_form_action_on_basis diff_at_smul, fderiv_fun_const_smul h_is_unit_diff]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma local_congruence_quadratic_defect_and_norm_estimates {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hfh : f =ᶠ[𝓝 y] h) (v : E) : complex_hessian_quadratic_form_main_multivariable_approximation f y v = complex_hessian_quadratic_form_main_multivariable_approximation h y v := by
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  rw [hfh.fderiv.fderiv_eq]

private lemma second_deriv_const_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (b : ℝ) (y v : E) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => f z + b) y v = complex_hessian_quadratic_form_main_multivariable_approximation f y v := by
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  have : fderiv ℝ (fun z => f z + b) = fderiv ℝ f := funext fun z => fderiv_add_const b
  rw [this]

private lemma norm_function_smooth_infinite {k : ℕ} : ContDiff ℝ ∞ (inner_product_of_up_maps_formula : (Fin k → complex_vector_main_multivariable_approximation N) → ℝ) := by
  have hE : ∀ a b : Fin k, ContDiff ℝ ∞ fun B : Fin k → complex_vector_main_multivariable_approximation N => star (B a) ⬝ᵥ B b := by
    intro a b
    simp only [dotProduct]
    refine ContDiff.sum fun i _ => ?_
    refine ContDiff.mul ?_ ?_
    · have h1 : ContDiff ℝ ∞ fun B : Fin k → complex_vector_main_multivariable_approximation N => B a i :=
        (contDiff_apply ℝ ℂ i).comp (contDiff_apply ℝ (complex_vector_main_multivariable_approximation N) a)
      exact (Complex.conjCLE.contDiff).comp h1
    · exact (contDiff_apply ℝ ℂ i).comp (contDiff_apply ℝ (complex_vector_main_multivariable_approximation N) b)
  have det_bound_divisibility : ContDiff ℝ ∞ fun B : Fin k → complex_vector_main_multivariable_approximation N => (Matrix.of fun a b => star (B a) ⬝ᵥ B b).det := by
    simp only [Matrix.det_apply]
    refine ContDiff.sum fun σ _ => ?_
    refine ContDiff.const_smul _ ?_
    exact contDiff_prod fun i _ => hE _ _
  exact Complex.reCLM.contDiff.comp det_bound_divisibility

private lemma smooth_2 : ContDiff ℝ ∞ (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma analytic_composition_at_point {χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N} {U : Set (complex_vector_main_multivariable_approximation n)} (hU : IsOpen U)
    (hχ : AnalyticOnNhd ℂ χ U) {t : complex_vector_main_multivariable_approximation n} (ht : t ∈ U) : AnalyticAt ℂ (analytic_jacobian_extension χ) t := by
  rw [show analytic_jacobian_extension χ = fun x i => analytic_jacobian_extension χ x i from rfl, analyticAt_pi_iff]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [analytic_jacobian_extension] using hχ t ht
  · have h1 : AnalyticAt ℂ (fderiv ℂ χ) t := hχ.fderiv_of_isOpen hU t ht
    have h2 : AnalyticAt ℂ (fun x => (ContinuousLinearMap.apply ℂ (complex_vector_main_multivariable_approximation N) (standard_basis_vector_main_multivariable_approximation j)) (fderiv ℂ χ x)) t :=
      (ContinuousLinearMap.apply ℂ (complex_vector_main_multivariable_approximation N) (standard_basis_vector_main_multivariable_approximation j)).analyticAt _ |>.comp h1
    simpa [analytic_jacobian_extension] using h2

private lemma log_norm_sq_fderiv_zero (hL : second_derivative_axioms) (hG : weight_bound_properties) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} {y : E} (hg : AnalyticAt ℂ g y) (hy : g y ≠ 0) (v : E) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => Real.log (‖g z‖ ^ 2)) y v = 0 := by
  set G : E → complex_vector_main_multivariable_approximation 1 := fun z _ => g z with h_zero
  have analytic_at_g : AnalyticAt ℂ G y := analyticAt_pi_iff.2 fun _ => hg
  have kernel_nonzero : G y ≠ 0 := fun h => hy (congrFun h 0)
  have analytic_at_squared_norm : ContDiff ℝ 2 (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation 1 → ℝ) :=
    ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
  have hpos : squared_norm_sum_main_multivariable_approximation (G y) ≠ 0 := by simp [squared_norm_sum_main_multivariable_approximation, G, hy]
  have hcd : ContDiffAt ℝ 2 (fun x => Real.log (squared_norm_sum_main_multivariable_approximation x)) (G y) := analytic_at_squared_norm.contDiffAt.log hpos
  have h_sum_elim_eq : (fun z => Real.log (‖g z‖ ^ 2)) = (fun x : complex_vector_main_multivariable_approximation 1 => Real.log (squared_norm_sum_main_multivariable_approximation x)) ∘ G := by
    funext z; simp [squared_norm_sum_main_multivariable_approximation, G]
  rw [h_sum_elim_eq, hL.2.1 E (complex_vector_main_multivariable_approximation 1) (fun x => Real.log (squared_norm_sum_main_multivariable_approximation x)) G y v hcd analytic_at_g, ((hG 1 0).2 (G y) kernel_nonzero).2 _ |>.1]
  simp only [normalized_schur_complement, squared_norm_sum_main_multivariable_approximation, dotProduct, Fin.sum_univ_one, Pi.star_apply, norm_mul, mul_pow, RCLike.star_def,
    Complex.norm_conj]
  ring

private lemma cone_frame_matrix_determinant_scaling (hG : weight_bound_properties) (C : Cone N n) {y : complex_vector_main_multivariable_approximation N} (D : complex_vector_main_multivariable_approximation n →L[ℂ] complex_vector_main_multivariable_approximation N)
    (hfr : C.matrix_submodule_retraction y (Fin.cons y fun j => D (standard_basis_vector_main_multivariable_approximation j))) (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) :
    C.matrix_submodule_retraction y (Fin.cons y fun j => D (M j)) ∧
      inner_product_of_up_maps_formula (Fin.cons y fun j => D (M j) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) =
        ‖M.det‖ ^ 2 * inner_product_of_up_maps_formula (Fin.cons y fun j => D (standard_basis_vector_main_multivariable_approximation j) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) := by
  set B : Fin (n + 1) → complex_vector_main_multivariable_approximation N := Fin.cons y fun j => D (standard_basis_vector_main_multivariable_approximation j) with hB
  have h_mult_jacobian : ∀ i, D (M i) = ∑ k, M i k • D (standard_basis_vector_main_multivariable_approximation k) := by
    intro i
    have : M i = ∑ k, M i k • standard_basis_vector_main_multivariable_approximation k := by
      ext l
      simp [standard_basis_vector_main_multivariable_approximation, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    simp [map_sum, map_smul]
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun a b => Fin.cases (Fin.cases 1 (fun _ => 0) b) (fun i => Fin.cases 0 (fun k => M i k) b) a
  have derivation_comb_zero : (Fin.cons y fun j => D (M j) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) = fun a => ∑ b, M' a b • B b := by
    funext a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp [M', B, Fin.sum_univ_succ]
    · simp [M', B, Fin.sum_univ_succ, h_mult_jacobian]
  have det_bound_divisibility : M'.det = M.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [M', Fin.cases_zero, Fin.cases_succ, Fin.succAbove_zero]
    simp
    congr 1
  obtain ⟨-, hpos, h_linear_map_2⟩ := (hG N (n + 1)).1 B
  have gram_det_result : inner_product_of_up_maps_formula (Fin.cons y fun j => D (M j) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) = ‖M.det‖ ^ 2 * inner_product_of_up_maps_formula B := by
    rw [derivation_comb_zero, h_linear_map_2 M', det_bound_divisibility]
  refine ⟨⟨hfr.1, fun a => ?_, ?_⟩, gram_det_result⟩
  · refine Fin.cases ?_ (fun i => ?_) a
    · simpa [B] using hfr.2.1 0
    · intro j
      simp only [Fin.cons_succ, h_mult_jacobian, dotProduct_sum, dotProduct_smul]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk : C.busemann_retraction_structure y (D (standard_basis_vector_main_multivariable_approximation k)) := by simpa [B] using hfr.2.1 k.succ
      simp [hk j]
  · have hB0 : 0 < inner_product_of_up_maps_formula B := hpos.2 hfr.2.2
    have omega1_relation : 0 < ‖M.det‖ ^ 2 := by positivity
    exact ((hG N (n + 1)).1 _).2.1.1 (by rw [gram_det_result]; positivity)

private lemma support_function_lower_bound_cone_bound_implication_chain {C : cone_with_dual_gauss_kernel N n} {δ D : ℝ} {z : complex_vector_main_multivariable_approximation N} (hD : ∀ φ, C.global_good_frame_hypothesis δ φ → -D ≤ φ z)
    {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : C.global_good_frame_hypothesis δ φ) : C.infimum_of_admissible_values δ z ≤ φ z :=
  csInf_le ⟨-D, by rintro a ⟨ψ, hψ, rfl⟩; exact hD ψ hψ⟩ ⟨φ, hφ, rfl⟩

private lemma support_function_lower_bound_by_D (hS : cone_admissibility_conditions) {C : cone_with_dual_gauss_kernel N n} {δ D : ℝ} (hn : 0 < n) {z : complex_vector_main_multivariable_approximation N}
    (hD : ∀ φ, C.global_good_frame_hypothesis δ φ → -D ≤ φ z) : -D ≤ C.infimum_of_admissible_values δ z := by
  obtain ⟨c, hc⟩ := (hS N n C δ hn).1
  exact le_csInf ⟨_, _, hc, rfl⟩ (by rintro a ⟨ψ, hψ, rfl⟩; exact hD ψ hψ)

private lemma exists_cone_function_near_bound (hS : cone_admissibility_conditions) {C : cone_with_dual_gauss_kernel N n} {δ : ℝ} (hn : 0 < n) (z : complex_vector_main_multivariable_approximation N) {η : ℝ}
    (hη : 0 < η) : ∃ φ, C.global_good_frame_hypothesis δ φ ∧ φ z < C.infimum_of_admissible_values δ z + η := by
  obtain ⟨c, hc⟩ := (hS N n C δ hn).1
  obtain ⟨a, ⟨φ, hφ, rfl⟩, ha⟩ :=
    Real.lt_sInf_add_pos (s := {a | ∃ ψ, C.global_good_frame_hypothesis δ ψ ∧ ψ z = a}) ⟨_, _, hc, rfl⟩ hη
  exact ⟨φ, hφ, ha⟩

private def potential_function_main_multivariable_approximation (δ : ℝ) (χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N) (g : complex_vector_main_multivariable_approximation n → ℂ) (s : complex_vector_main_multivariable_approximation n) : ℝ :=
  (1 + δ) * Real.log (inner_product_of_up_maps_formula (analytic_jacobian_extension χ s)) - (n + 1 - δ) * Real.log (squared_norm_sum_main_multivariable_approximation (χ s)) - (1 + δ) * Real.log (‖g s‖ ^ 2)

private lemma potential_smooth (hG : weight_bound_properties) {C : Cone N n} {δ : ℝ} {U : Set (complex_vector_main_multivariable_approximation n)}
    {χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N} {g : complex_vector_main_multivariable_approximation n → ℂ} (hU : IsOpen U) (hχ : AnalyticOnNhd ℂ χ U)
    (hg : AnalyticOnNhd ℂ g U) {s : complex_vector_main_multivariable_approximation n} (hs : s ∈ U) (hfr : C.matrix_submodule_retraction (χ s) (analytic_jacobian_extension χ s)) (hgs : g s ≠ 0) :
    ContDiffAt ℝ ∞ (potential_function_main_multivariable_approximation δ χ g) s := by
  have left_kernel_of_one_minus_eps : ContDiffAt ℝ ∞ (analytic_jacobian_extension χ) s :=
    ((analytic_composition_at_point hU hχ hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hX : ContDiffAt ℝ ∞ χ s := ((hχ s hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have g_plus_two_le_error : ContDiffAt ℝ ∞ g s := ((hg s hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have gram_det_result : 0 < inner_product_of_up_maps_formula (analytic_jacobian_extension χ s) := ((hG N (n + 1)).1 _).2.1.2 hfr.2.2
  have hy : χ s ≠ 0 := hfr.1.1
  have analytic_at_squared_norm : 0 < squared_norm_sum_main_multivariable_approximation (χ s) := by
    unfold squared_norm_sum_main_multivariable_approximation
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by have := norm_pos_iff.2 hi; positivity⟩
  unfold potential_function_main_multivariable_approximation
  refine ((contDiffAt_const.mul ((norm_function_smooth_infinite.contDiffAt.comp s left_kernel_of_one_minus_eps).log gram_det_result.ne')).sub
    (contDiffAt_const.mul ((smooth_2.contDiffAt.comp s hX).log analytic_at_squared_norm.ne'))).sub
    (contDiffAt_const.mul (((contDiff_norm_sq ℝ).contDiffAt.comp s g_plus_two_le_error).log (by simp [hgs])))

private lemma cone_derivative_identity (hL : second_derivative_axioms) (hG : weight_bound_properties) (hF : hermitian_majorant_and_circle_average) {C : cone_with_dual_gauss_kernel N n} {δ : ℝ} {U : Set (complex_vector_main_multivariable_approximation n)}
    {χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N} {g : complex_vector_main_multivariable_approximation n → ℂ} (hU : IsOpen U) (hχ : AnalyticOnNhd ℂ χ U)
    (hg : AnalyticOnNhd ℂ g U) (hfr : ∀ t ∈ U, C.matrix_submodule_retraction (χ t) (analytic_jacobian_extension χ t) ∧ g t ≠ 0)
    {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) {ψ' : complex_vector_main_multivariable_approximation n → ℝ} (hψ' : ContDiff ℝ ∞ ψ') {t₀ : complex_vector_main_multivariable_approximation n}
    (ht₀ : t₀ ∈ U) (heq : ∀ᶠ s in 𝓝 t₀, φ (χ s) + potential_function_main_multivariable_approximation δ χ g s = ψ' s) (v : complex_vector_main_multivariable_approximation n) :
    C.submodule_x δ φ (χ t₀) (fderiv ℂ χ t₀ v) = complex_hessian_quadratic_form_main_multivariable_approximation ψ' t₀ v := by
  set L : ℂ → complex_vector_main_multivariable_approximation n := fun ζ => t₀ + ζ • v with hessian_def
  have h_analytic_on_ball_2 : AnalyticAt ℂ L 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have l_pos : L 0 = t₀ := by simp [hessian_def]
  have h_theta_3 : HasDerivAt L v 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add t₀
    rw [one_smul] at h
    exact h
  have h_exp_growth : Tendsto L (𝓝 0) (𝓝 t₀) := by
    have := h_analytic_on_ball_2.continuousAt.tendsto; rwa [l_pos] at this
  have h_ball_event : AnalyticAt ℂ (χ ∘ L) 0 := by
    have := hχ t₀ ht₀; rw [← l_pos] at this; exact this.comp h_analytic_on_ball_2
  have h_alg_indep_basis : AnalyticAt ℂ (analytic_jacobian_extension χ ∘ L) 0 := by
    have := analytic_composition_at_point hU hχ ht₀; rw [← l_pos] at this; exact this.comp h_analytic_on_ball_2
  have hframes : ∀ᶠ ζ in 𝓝 (0 : ℂ), C.matrix_submodule_retraction ((χ ∘ L) ζ) ((analytic_jacobian_extension χ ∘ L) ζ) := by
    filter_upwards [h_exp_growth (hU.mem_nhds ht₀)] with ζ hζ using (hfr _ hζ).1
  obtain ⟨-, h_main_hypothesis⟩ := (hF N n C δ φ hφ).2.2.1 (χ ∘ L) (analytic_jacobian_extension χ ∘ L) 0 h_ball_event h_alg_indep_basis hframes
  have h_log_height_nonneg_2 : (χ ∘ L) 0 = χ t₀ := by simp [l_pos]
  have h_diff_at_zero : deriv (χ ∘ L) 0 = fderiv ℂ χ t₀ v := by
    have chi_differentiable_at : HasFDerivAt χ (fderiv ℂ χ t₀) t₀ := (hχ t₀ ht₀).differentiableAt.hasFDerivAt
    exact (chi_differentiable_at.comp_hasDerivAt_of_eq 0 h_theta_3 l_pos.symm).deriv
  rw [h_log_height_nonneg_2, h_diff_at_zero] at h_main_hypothesis
  rw [← h_main_hypothesis]
  have hloc : (fun ζ => weighted_log_potential δ φ ((χ ∘ L) ζ) ((analytic_jacobian_extension χ ∘ L) ζ)) =ᶠ[𝓝 0]
      fun ζ => (ψ' ∘ L) ζ + (1 + δ) * Real.log (‖(g ∘ L) ζ‖ ^ 2) := by
    filter_upwards [h_exp_growth heq] with ζ hζ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hζ
    simp only [Function.comp_apply, weighted_log_potential] at hζ ⊢
    unfold potential_function_main_multivariable_approximation at hζ
    linarith
  have g_in_closure : AnalyticAt ℂ (g ∘ L) 0 := by
    have := hg t₀ ht₀; rw [← l_pos] at this; exact this.comp h_analytic_on_ball_2
  have h_comp_ne_zero : (g ∘ L) 0 ≠ 0 := by simpa [l_pos] using (hfr t₀ ht₀).2
  have h_cont_diff_at : ContDiffAt ℝ 2 (ψ' ∘ L) 0 :=
    hψ'.contDiffAt.of_le (by norm_num) |>.comp 0 (h_analytic_on_ball_2.contDiffAt.restrict_scalars ℝ)
  have h_log_two_nonneg : ContDiffAt ℝ 2 (fun ζ => Real.log (‖(g ∘ L) ζ‖ ^ 2)) 0 := by
    refine ContDiffAt.log ?_ (by positivity)
    exact (contDiff_norm_sq ℝ).contDiffAt.comp 0 (g_in_closure.contDiffAt.restrict_scalars ℝ)
  rw [local_congruence_quadratic_defect_and_norm_estimates hloc, second_derivative_additive_linearity _ h_cont_diff_at h_log_two_nonneg, log_norm_sq_fderiv_zero hL hG g_in_closure h_comp_ne_zero, mul_zero, add_zero]
  have hchain := hL.2.1 ℂ (complex_vector_main_multivariable_approximation n) ψ' L 0 1 (by rw [l_pos]; exact hψ'.contDiffAt.of_le (by norm_num)) h_analytic_on_ball_2
  rw [hchain, l_pos, h_theta_3.hasFDerivAt.fderiv]
  simp

private lemma main_inequality_local_max (hL : second_derivative_axioms) (hG : weight_bound_properties) (hC : cone_regularization_property) (hF : hermitian_majorant_and_circle_average)
    (hS : cone_admissibility_conditions) (h_meet_step : potential_local_approximation) (hE : main_implication_framework) {C : cone_with_dual_gauss_kernel N n} {δ : ℝ} {U : Set (complex_vector_main_multivariable_approximation n)}
    {χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N} {g : complex_vector_main_multivariable_approximation n → ℂ} {w : complex_vector_main_multivariable_approximation n → ℝ} (hn : 0 < n) (hU : IsOpen U)
    (hχ : AnalyticOnNhd ℂ χ U) (hg : AnalyticOnNhd ℂ g U)
    (hfr : ∀ t ∈ U, C.matrix_submodule_retraction (χ t) (analytic_jacobian_extension χ t) ∧ g t ≠ 0)
    (hw : ∀ t ∈ U, w t = potential_function_main_multivariable_approximation δ χ g t + C.infimum_of_admissible_values δ (χ t)) {t₀ : complex_vector_main_multivariable_approximation n} (ht₀ : t₀ ∈ U) {D c : ℝ}
    (hD : ∀ φ, C.global_good_frame_hypothesis δ φ → -D ≤ φ (χ t₀)) (hc : 0 < c)
    (hq : c * (Real.exp D * squared_norm_sum_main_multivariable_approximation (χ t₀) ^ (n + 1)) ≤ inner_product_of_up_maps_formula (analytic_jacobian_extension χ t₀)) {ψ : complex_vector_main_multivariable_approximation n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hmax : IsLocalMax (w - ψ) t₀) : matrix_determinant_bound_main_multivariable_approximation c ψ t₀ := by
  intro M hM
  by_contra hlt
  push Not at hlt
  obtain ⟨hfr_witness, hg₀⟩ := hfr t₀ ht₀
  set y := χ t₀ with hy
  set ψ' : complex_vector_main_multivariable_approximation n → ℝ := fun s => ψ s + (w t₀ - ψ t₀) with hψ'
  have psi_smooth : ContDiff ℝ ∞ ψ' := hψ.add contDiff_const
  set Ψ : complex_vector_main_multivariable_approximation n → ℝ := fun s => ψ' s - potential_function_main_multivariable_approximation δ χ g s with hΨ
  have cont_diff_eventually : ∀ᶠ s in 𝓝 t₀, ContDiffAt ℝ ∞ Ψ s := by
    filter_upwards [hU.mem_nhds ht₀] with s hs
    exact psi_smooth.contDiffAt.sub (potential_smooth hG hU hχ hg hs (hfr s hs).1 (hfr s hs).2)
  obtain ⟨φ', h_phi_exists_3, h_remainder_14⟩ := hE N n χ t₀ Ψ (hχ t₀ ht₀) hfr_witness.2.2 cont_diff_eventually
  have h_infimum_eq : Ψ t₀ = C.infimum_of_admissible_values δ y := by
    simp only [hΨ, hψ', hw t₀ ht₀]; ring
  have h_phi_infimum_eq : φ' y = C.infimum_of_admissible_values δ y := by rw [h_remainder_14.self_of_nhds, h_infimum_eq]
  have hW : ∀ᶠ s in 𝓝 t₀, s ∈ U ∧ φ' (χ s) = Ψ s ∧ (w - ψ) s ≤ (w - ψ) t₀ :=
    (show ∀ᶠ s in 𝓝 t₀, s ∈ U from hU.mem_nhds ht₀).and (h_remainder_14.and hmax)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ z in 𝓝[C.cone_set] y, ∀ η > 0, ∃ φ, C.global_good_frame_hypothesis δ φ ∧ φ z < φ' z + η := by
    have embed_extended_into_augmented := ((hC N n C.toCone).2.2 y hfr_witness.1).2.2.2.2 χ t₀ (hχ t₀ ht₀) rfl
      (by filter_upwards [hU.mem_nhds ht₀] with s hs using (hfr s hs).1) _ hW
    filter_upwards [embed_extended_into_augmented, self_mem_nhdsWithin] with z hzs hz η hη
    obtain ⟨s, ⟨hsU, hs_mem, h_zero_set_cond⟩, a, rfl⟩ := hzs
    have ha : a ≠ 0 := by rintro rfl; exact hz.1 (zero_smul _ _)
    obtain ⟨φ, hφ, h_cone_near_bound⟩ := exists_cone_function_near_bound hS hn (χ s) hη
    refine ⟨φ, hφ, ?_⟩
    rw [hφ.1.2 a (χ s) ha, h_phi_exists_3.2 a (χ s) ha, hs_mem]
    have h1 := hw s hsU
    have h2 := hw t₀ ht₀
    simp only [Pi.sub_apply] at h_zero_set_cond
    simp only [hΨ, hψ']
    linarith
  have det_bound_divisibility : M.det ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hM; norm_num at hM
  obtain ⟨h_det_scaling, h_det_scaling_2⟩ := cone_frame_matrix_determinant_scaling hG C.toCone (fderiv ℂ χ t₀) hfr_witness M det_bound_divisibility
  have hsup : C.good_frame_exists δ φ' y := by
    refine ⟨fun j => fderiv ℂ χ t₀ (M j), h_det_scaling, ?_, ?_⟩
    · have heq : ∀ᶠ s in 𝓝 t₀, φ' (χ s) + potential_function_main_multivariable_approximation δ χ g s = ψ' s := by
        filter_upwards [h_remainder_14] with s hs
        rw [hs]; simp only [hΨ]; ring
      calc ∑ j, C.submodule_x δ φ' y (fderiv ℂ χ t₀ (M j)) = ∑ j, complex_hessian_quadratic_form_main_multivariable_approximation ψ t₀ (M j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [cone_derivative_identity hL hG hF hU hχ hg hfr h_phi_exists_3 psi_smooth ht₀ heq (M j)]
            exact second_deriv_const_add ψ (w t₀ - ψ t₀) t₀ (M j)
        _ < n := hlt
    · have hG₀ : 0 < inner_product_of_up_maps_formula (analytic_jacobian_extension χ t₀) := ((hG N (n + 1)).1 _).2.1.2 hfr_witness.2.2
      have hgr : inner_product_of_up_maps_formula (Fin.cons y fun j => fderiv ℂ χ t₀ (M j) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) =
          ‖M.det‖ ^ 2 * inner_product_of_up_maps_formula (analytic_jacobian_extension χ t₀) := h_det_scaling_2
      rw [hgr, h_phi_infimum_eq]
      have hP : 0 ≤ squared_norm_sum_main_multivariable_approximation y ^ (n + 1) := pow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) _
      have exp_nilpotent_intertiner : Real.exp (-C.infimum_of_admissible_values δ y) ≤ Real.exp D :=
        Real.exp_le_exp.2 (by linarith [support_function_lower_bound_by_D hS hn hD])
      have h1 : Real.exp (-C.infimum_of_admissible_values δ y) * squared_norm_sum_main_multivariable_approximation y ^ (n + 1) ≤ Real.exp D * squared_norm_sum_main_multivariable_approximation y ^ (n + 1) :=
        mul_le_mul_of_nonneg_right exp_nilpotent_intertiner hP
      have h2 : c * (Real.exp D * squared_norm_sum_main_multivariable_approximation y ^ (n + 1)) < c * (‖M.det‖ ^ 2 * inner_product_of_up_maps_formula (analytic_jacobian_extension χ t₀)) := by
        nlinarith
      linarith [lt_of_mul_lt_mul_left h2 hc.le]
  obtain ⟨φ, hφ, h_cone_near_bound⟩ := h_meet_step N n C δ φ' y hn h_phi_exists_3 hsup homogeneous_form_eval_diophantine_approximation_main_2
  have := support_function_lower_bound_cone_bound_implication_chain hD hφ
  linarith

theorem main_proposition_chain_main_multivariable_approximation : prop_chain_c_implication := by
  intro hL hG hC hF hS h_meet_step hE N n C δ U χ g w hn hU hχ hg hw
  have hfr : ∀ t ∈ U, C.matrix_submodule_retraction (χ t) (analytic_jacobian_extension χ t) ∧ g t ≠ 0 := fun t ht => ⟨(hw t ht).1, (hw t ht).2.1⟩
  have hw' : ∀ t ∈ U, w t = potential_function_main_multivariable_approximation δ χ g t + C.infimum_of_admissible_values δ (χ t) := by
    intro t ht; rw [(hw t ht).2.2.1]; simp only [weighted_log_potential, potential_function_main_multivariable_approximation]; ring
  have hcont : ∀ t ∈ U, ContinuousAt (potential_function_main_multivariable_approximation δ χ g) t := fun t ht =>
    (potential_smooth hG hU hχ hg ht (hfr t ht).1 (hfr t ht).2).continuousAt
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ t ∈ U, ∃ D, ∀ᶠ s in 𝓝 t, s ∈ U ∧ ∀ φ, C.global_good_frame_hypothesis δ φ → -D ≤ φ (χ s) := by
    intro t ht
    obtain ⟨D, hD⟩ := (hw t ht).2.2.2
    exact ⟨D, (show ∀ᶠ s in 𝓝 t, s ∈ U from hU.mem_nhds ht).and hD⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht a ha
    obtain ⟨D, hD⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure t ht
    obtain ⟨φ, hφ, h_cone_near_bound⟩ := exists_cone_function_near_bound hS hn (χ t) (sub_pos.2 ha)
    have h_chi_ne_zero : χ t ≠ 0 := (hfr t ht).1.1.1
    have hφc : ContinuousAt (fun s => φ (χ s)) t :=
      (hφ.1.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds h_chi_ne_zero)).comp (hχ t ht).continuousAt
    have hk : potential_function_main_multivariable_approximation δ χ g t + φ (χ t) < a := by rw [hw' t ht] at h_cone_near_bound; linarith
    have homogeneous_form_eval_diophantine_approximation_main_2 := ((hcont t ht).add hφc).eventually (eventually_lt_nhds hk)
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, hD] with s hs h_pow
    simp only [Pi.add_apply] at hs
    rw [hw' s h_pow.1]
    linarith [support_function_lower_bound_cone_bound_implication_chain h_pow.2 hφ]
  · intro t ht
    obtain ⟨D, hD⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure t ht
    refine ⟨potential_function_main_multivariable_approximation δ χ g t - 1 - D, ?_⟩
    filter_upwards [hD, (hcont t ht).eventually (eventually_gt_nhds (sub_one_lt (potential_function_main_multivariable_approximation δ χ g t)))]
      with s h_pow hs
    rw [hw' s h_pow.1]
    linarith [support_function_lower_bound_by_D hS hn h_pow.2]
  · intro t ht
    obtain ⟨D, hD⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure t ht
    have hG₀ : 0 < inner_product_of_up_maps_formula (analytic_jacobian_extension χ t) := ((hG N (n + 1)).1 _).2.1.2 (hfr t ht).1.2.2
    have analytic_at_squared_norm : 0 < squared_norm_sum_main_multivariable_approximation (χ t) := by
      unfold squared_norm_sum_main_multivariable_approximation
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (hfr t ht).1.1.1
      exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by have := norm_pos_iff.2 hi; positivity⟩
    set c := inner_product_of_up_maps_formula (analytic_jacobian_extension χ t) / (2 * (Real.exp D * squared_norm_sum_main_multivariable_approximation (χ t) ^ (n + 1))) with h_c_def_3
    have hc : 0 < c := by positivity
    have hqt : 0 < inner_product_of_up_maps_formula (analytic_jacobian_extension χ t) - c * (Real.exp D * squared_norm_sum_main_multivariable_approximation (χ t) ^ (n + 1)) := by
      have next_witness : c * (Real.exp D * squared_norm_sum_main_multivariable_approximation (χ t) ^ (n + 1)) = inner_product_of_up_maps_formula (analytic_jacobian_extension χ t) / 2 := by
        rw [h_c_def_3]; field_simp
      linarith
    have hqc : ContinuousAt (fun s => inner_product_of_up_maps_formula (analytic_jacobian_extension χ s) - c * (Real.exp D * squared_norm_sum_main_multivariable_approximation (χ s) ^ (n + 1))) t :=
      (norm_function_smooth_infinite.continuous.continuousAt.comp (analytic_composition_at_point hU hχ ht).continuousAt).sub
        (continuousAt_const.mul (continuousAt_const.mul
          ((smooth_2.continuous.continuousAt.comp (hχ t ht).continuousAt).pow _)))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hD.and (hqc.eventually (eventually_gt_nhds hqt)))
    refine ⟨r, hr, c, hc, ?_⟩
    intro s hs ψ hψ hmax
    obtain ⟨⟨hsU, h_pow⟩, hsq⟩ := hball hs
    exact main_inequality_local_max hL hG hC hF hS h_meet_step hE hn hU hχ hg hfr hw' hsU h_pow hc (by simp at hsq; linarith)
      hψ hmax

end bounded_height_framework.main_multivariable_approximation
