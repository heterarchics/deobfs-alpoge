import Proofs.cone_bound_implication_chain

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

variable {N n : ℕ}

private lemma second_derivative_additive_linearity {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E} (a : ℝ)
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => f z + a * h z) y v = complex_hessian_quadratic_form_main_multivariable_approximation f y v + a * complex_hessian_quadratic_form_main_multivariable_approximation h y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have norm_le_one_2 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ h z :=
    (hh.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have heq : fderiv ℝ (fun z => f z + a * h z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + a • fderiv ℝ h z := by
    filter_upwards [hf1, norm_le_one_2] with z hfz h_diff_3
    rw [fderiv_fun_add hfz (h_diff_3.const_mul a), fderiv_const_mul h_diff_3]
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

private lemma norm_function_smooth_infinite {k : ℕ} : ContDiff ℝ ∞ (gram_matrix_of_function : (Fin k → complex_vector_main_multivariable_approximation N) → ℝ) := by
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

private lemma norm_sq_smooth : ContDiff ℝ ∞ (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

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


private lemma analytic_at_mv_poly_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → complex_vector_main_multivariable_approximation N} {x : E}
    (hf : AnalyticAt ℂ f x) (p : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun s => MvPolynomial.eval (f s) p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (analyticAt_pi_iff.1 hf i)

private lemma field_evaluation_linear_combination {R P m : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N)
    (a : Fin m → ℂ) (c : Fin m → complex_vector_main_multivariable_approximation R) : eval_polynomial_family σ y (∑ k, a k • c k) = ∑ k, a k • eval_polynomial_family σ y (c k) := by
  funext l
  simp only [eval_polynomial_family, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

private lemma analytic_at_pair_apply (C : Pair N n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : E → complex_vector_main_multivariable_approximation N} {c : E → Fin n → complex_vector_main_multivariable_approximation C.R} {x : E} (hX : AnalyticAt ℂ X x) (hc : AnalyticAt ℂ c x) :
    AnalyticAt ℂ (fun s => C.weierstrass_triple (X s) (c s)) x := by
  rw [analyticAt_pi_iff]
  intro b
  rw [analyticAt_pi_iff]
  intro a
  refine Fin.cases ?_ (fun j => ?_) b
  · simpa [Pair.weierstrass_triple] using analytic_at_mv_poly_eval hX (C.euler a)
  · simp only [Pair.weierstrass_triple, Fin.cons_succ, eval_polynomial_family]
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    exact (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hc j) i).mul (analytic_at_mv_poly_eval hX _)

private lemma pair_determinant_scaling_identity (hG : weight_bound_properties) (C : Pair N n) {y : complex_vector_main_multivariable_approximation N} {c : Fin n → complex_vector_main_multivariable_approximation C.R}
    (D : complex_vector_main_multivariable_approximation n →L[ℂ] complex_vector_main_multivariable_approximation N) (hc : C.polynomial_basis_property y c) (hD : ∀ j, eval_polynomial_family C.field y (c j) = D (pigeonhole_large_coordinate j))
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) :
    C.polynomial_basis_property y (fun j => ∑ k, M j k • c k) ∧ (∀ j, eval_polynomial_family C.field y (∑ k, M j k • c k) = D (M j)) ∧
      gram_matrix_of_function (C.weierstrass_triple y fun j => ∑ k, M j k • c k) = ‖M.det‖ ^ 2 * gram_matrix_of_function (C.weierstrass_triple y c) := by
  have h_mult_jacobian : ∀ i, D (M i) = ∑ k, M i k • D (pigeonhole_large_coordinate k) := by
    intro i
    have : M i = ∑ k, M i k • pigeonhole_large_coordinate k := by
      ext l
      simp [pigeonhole_large_coordinate, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    simp [map_sum, map_smul]
  let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun a b => Fin.cases (Fin.cases 1 (fun _ => 0) b) (fun i => Fin.cases 0 (fun k => M i k) b) a
  have derivation_comb_zero : C.weierstrass_triple y (fun j => ∑ k, M j k • c k) = fun a => ∑ b, M' a b • C.weierstrass_triple y c b := by
    funext a
    refine Fin.cases ?_ (fun i => ?_) a
    · simp [M', Pair.weierstrass_triple, Fin.sum_univ_succ]
    · simp [M', Pair.weierstrass_triple, Fin.sum_univ_succ, field_evaluation_linear_combination]
  have det_bound_divisibility : M'.det = M.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [M', Fin.cases_zero, Fin.cases_succ, Fin.succAbove_zero]
    simp
    congr 1
  obtain ⟨-, hpos, h_linear_map_3⟩ := (hG C.P (n + 1)).1 (C.weierstrass_triple y c)
  have gram_det_result : gram_matrix_of_function (C.weierstrass_triple y fun j => ∑ k, M j k • c k) = ‖M.det‖ ^ 2 * gram_matrix_of_function (C.weierstrass_triple y c) := by
    rw [derivation_comb_zero, h_linear_map_3 M', det_bound_divisibility]
  refine ⟨⟨hc.1, ?_⟩, fun j => ?_, gram_det_result⟩
  · have h0 : 0 < gram_matrix_of_function (C.weierstrass_triple y c) := hpos.2 hc.2
    have omega1_relation : 0 < ‖M.det‖ ^ 2 := by positivity
    exact ((hG C.P (n + 1)).1 _).2.1.1 (by rw [gram_det_result]; positivity)
  · rw [field_evaluation_linear_combination, h_mult_jacobian]
    simp only [hD]

private lemma support_function_lower_bound_cone_bound_implication_chain {C : kahler_pair N n} {δ D : ℝ} {z : complex_vector_main_multivariable_approximation N} (hD : ∀ φ, C.global_good_frame_hypothesis δ φ → -D ≤ φ z)
    {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : C.global_good_frame_hypothesis δ φ) : C.infimum_of_admissible_values δ z ≤ φ z :=
  csInf_le ⟨-D, by rintro a ⟨ψ, hψ, rfl⟩; exact hD ψ hψ⟩ ⟨φ, hφ, rfl⟩

private lemma support_function_lower_bound_by_D (hS : admissible_potential_axioms) {C : kahler_pair N n} {δ D : ℝ} (hn : 0 < n) {z : complex_vector_main_multivariable_approximation N}
    (hD : ∀ φ, C.global_good_frame_hypothesis δ φ → -D ≤ φ z) : -D ≤ C.infimum_of_admissible_values δ z := by
  obtain ⟨c, hc⟩ := (hS N n C δ hn).1
  exact le_csInf ⟨_, _, hc, rfl⟩ (by rintro a ⟨ψ, hψ, rfl⟩; exact hD ψ hψ)

private lemma exists_cone_function_near_bound (hS : admissible_potential_axioms) {C : kahler_pair N n} {δ : ℝ} (hn : 0 < n) (z : complex_vector_main_multivariable_approximation N) {η : ℝ}
    (hη : 0 < η) : ∃ φ, C.global_good_frame_hypothesis δ φ ∧ φ z < C.infimum_of_admissible_values δ z + η := by
  obtain ⟨c, hc⟩ := (hS N n C δ hn).1
  obtain ⟨a, ⟨φ, hφ, rfl⟩, ha⟩ :=
    Real.lt_sInf_add_pos (s := {a | ∃ ψ, C.global_good_frame_hypothesis δ ψ ∧ ψ z = a}) ⟨_, _, hc, rfl⟩ hη
  exact ⟨φ, hφ, ha⟩


private def potential_function_definition (C : Pair N n) (δ : ℝ) (χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation n → Fin n → complex_vector_main_multivariable_approximation C.R)
    (g : complex_vector_main_multivariable_approximation n → ℂ) (s : complex_vector_main_multivariable_approximation n) : ℝ :=
  (1 + δ) * Real.log (gram_matrix_of_function (C.weierstrass_triple (χ s) (c s))) - ((n + 1) * (C.k + 1) - δ) * Real.log (squared_norm_sum_main_multivariable_approximation (χ s)) -
    (1 + δ) * Real.log (‖g s‖ ^ 2)

private lemma norm_pos_on_sphere {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation y := by
  unfold squared_norm_sum_main_multivariable_approximation
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by have := norm_pos_iff.2 hi; positivity⟩

private lemma contdiff_log_determinant (hG : weight_bound_properties) {C : Pair N n} {δ : ℝ} {U : Set (complex_vector_main_multivariable_approximation n)}
    {χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N} {c : complex_vector_main_multivariable_approximation n → Fin n → complex_vector_main_multivariable_approximation C.R} {g : complex_vector_main_multivariable_approximation n → ℂ} (hχ : AnalyticOnNhd ℂ χ U)
    (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U) {s : complex_vector_main_multivariable_approximation n} (hs : s ∈ U)
    (hb : C.polynomial_basis_property (χ s) (c s)) (hgs : g s ≠ 0) : ContDiffAt ℝ ∞ (potential_function_definition C δ χ c g) s := by
  have hV : ContDiffAt ℝ ∞ (fun s => C.weierstrass_triple (χ s) (c s)) s :=
    ((analytic_at_pair_apply C (hχ s hs) (hc s hs)).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hX : ContDiffAt ℝ ∞ χ s := ((hχ s hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have g_plus_two_le_error : ContDiffAt ℝ ∞ g s := ((hg s hs).restrictScalars (𝕜 := ℝ)).contDiffAt
  have gram_det_result : 0 < gram_matrix_of_function (C.weierstrass_triple (χ s) (c s)) := ((hG C.P (n + 1)).1 _).2.1.2 hb.2
  have analytic_at_squared_norm : 0 < squared_norm_sum_main_multivariable_approximation (χ s) := norm_pos_on_sphere hb.1.1
  unfold potential_function_definition
  exact ((contDiffAt_const.mul ((norm_function_smooth_infinite.contDiffAt.comp s hV).log gram_det_result.ne')).sub
    (contDiffAt_const.mul ((norm_sq_smooth.contDiffAt.comp s hX).log analytic_at_squared_norm.ne'))).sub
    (contDiffAt_const.mul (((contDiff_norm_sq ℝ).contDiffAt.comp s g_plus_two_le_error).log (by simp [hgs])))

private lemma directional_derivative_identity_cone_bound_implication_chain (hL : second_derivative_axioms) (hG : weight_bound_properties) (hF : differential_operator_axiom_holds) {C : kahler_pair N n} {δ : ℝ}
    {U : Set (complex_vector_main_multivariable_approximation n)} {χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N} {c : complex_vector_main_multivariable_approximation n → Fin n → complex_vector_main_multivariable_approximation C.R} {g : complex_vector_main_multivariable_approximation n → ℂ}
    (hU : IsOpen U) (hχ : AnalyticOnNhd ℂ χ U) (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U)
    (hfr : ∀ t ∈ U, C.polynomial_basis_property (χ t) (c t) ∧ g t ≠ 0) {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ)
    {ψ' : complex_vector_main_multivariable_approximation n → ℝ} (hψ' : ContDiff ℝ ∞ ψ') {t₀ : complex_vector_main_multivariable_approximation n} (ht₀ : t₀ ∈ U)
    (heq : ∀ᶠ s in 𝓝 t₀, φ (χ s) + potential_function_definition C.toPair δ χ c g s = ψ' s) (v : complex_vector_main_multivariable_approximation n) :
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
  have supported_by_k : AnalyticAt ℂ (c ∘ L) 0 := by
    have := hc t₀ ht₀; rw [← l_pos] at this; exact this.comp h_analytic_on_ball_2
  have eventually_dual_basis : ∀ᶠ ζ in 𝓝 (0 : ℂ), C.polynomial_basis_property ((χ ∘ L) ζ) ((c ∘ L) ζ) := by
    filter_upwards [h_exp_growth (hU.mem_nhds ht₀)] with ζ hζ using (hfr _ hζ).1
  obtain ⟨-, h_main_hypothesis_2⟩ := (hF N n C δ φ hφ).2.2.1 (χ ∘ L) (c ∘ L) 0 h_ball_event supported_by_k eventually_dual_basis
  have h_log_height_nonneg_3 : (χ ∘ L) 0 = χ t₀ := by simp [l_pos]
  have h_diff_at_zero_2 : deriv (χ ∘ L) 0 = fderiv ℂ χ t₀ v := by
    have chi_differentiable_at : HasFDerivAt χ (fderiv ℂ χ t₀) t₀ := (hχ t₀ ht₀).differentiableAt.hasFDerivAt
    exact (chi_differentiable_at.comp_hasDerivAt_of_eq 0 h_theta_3 l_pos.symm).deriv
  rw [h_log_height_nonneg_3, h_diff_at_zero_2] at h_main_hypothesis_2
  rw [← h_main_hypothesis_2]
  have hloc : (fun ζ => C.weighted_log_potential δ φ ((χ ∘ L) ζ) ((c ∘ L) ζ)) =ᶠ[𝓝 0]
      fun ζ => (ψ' ∘ L) ζ + (1 + δ) * Real.log (‖(g ∘ L) ζ‖ ^ 2) := by
    filter_upwards [h_exp_growth heq] with ζ hζ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hζ
    simp only [Function.comp_apply, Pair.weighted_log_potential] at hζ ⊢
    unfold potential_function_definition at hζ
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

private lemma schwarz_lemma_bound_cone_bound_implication_chain (hL : second_derivative_axioms) (hG : weight_bound_properties) (hC : cone_regularization_property) (hE : main_implication_framework) (hF : differential_operator_axiom_holds)
    (hS : admissible_potential_axioms) (h_meet_step : potential_local_approximation) {C : kahler_pair N n} {δ : ℝ} {U : Set (complex_vector_main_multivariable_approximation n)} {χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N}
    {c : complex_vector_main_multivariable_approximation n → Fin n → complex_vector_main_multivariable_approximation C.R} {g : complex_vector_main_multivariable_approximation n → ℂ} {w : complex_vector_main_multivariable_approximation n → ℝ} (hn : 0 < n) (hU : IsOpen U)
    (hχ : AnalyticOnNhd ℂ χ U) (hc : AnalyticOnNhd ℂ c U) (hg : AnalyticOnNhd ℂ g U)
    (hfr : ∀ t ∈ U, C.matrix_submodule_retraction (χ t) (analytic_jacobian_extension χ t) ∧ C.polynomial_basis_property (χ t) (c t) ∧
      (∀ j, eval_polynomial_family C.field (χ t) (c t j) = fderiv ℂ χ t (pigeonhole_large_coordinate j)) ∧ g t ≠ 0)
    (hw : ∀ t ∈ U, w t = potential_function_definition C.toPair δ χ c g t + C.infimum_of_admissible_values δ (χ t)) {t₀ : complex_vector_main_multivariable_approximation n} (ht₀ : t₀ ∈ U)
    {D κ : ℝ} (hD : ∀ φ, C.global_good_frame_hypothesis δ φ → -D ≤ φ (χ t₀)) (hκ : 0 < κ)
    (hq : κ * (Real.exp D * squared_norm_sum_main_multivariable_approximation (χ t₀) ^ ((n + 1) * (C.k + 1))) ≤ gram_matrix_of_function (C.weierstrass_triple (χ t₀) (c t₀)))
    {ψ : complex_vector_main_multivariable_approximation n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hmax : IsLocalMax (w - ψ) t₀) : matrix_determinant_bound_main_multivariable_approximation κ ψ t₀ := by
  intro M hM
  by_contra hlt
  push Not at hlt
  obtain ⟨hfr_witness, hb₀, h_eventually_2, -⟩ := hfr t₀ ht₀
  have hbg : ∀ t ∈ U, C.polynomial_basis_property (χ t) (c t) ∧ g t ≠ 0 := fun t ht => ⟨(hfr t ht).2.1, (hfr t ht).2.2.2⟩
  set y := χ t₀ with hy
  set ψ' : complex_vector_main_multivariable_approximation n → ℝ := fun s => ψ s + (w t₀ - ψ t₀) with hψ'
  have psi_smooth : ContDiff ℝ ∞ ψ' := hψ.add contDiff_const
  set Ψ : complex_vector_main_multivariable_approximation n → ℝ := fun s => ψ' s - potential_function_definition C.toPair δ χ c g s with hΨ
  have cont_diff_eventually : ∀ᶠ s in 𝓝 t₀, ContDiffAt ℝ ∞ Ψ s := by
    filter_upwards [hU.mem_nhds ht₀] with s hs
    exact psi_smooth.contDiffAt.sub (contdiff_log_determinant hG hχ hc hg hs (hbg s hs).1 (hbg s hs).2)
  obtain ⟨φ', h_phi_exists_3, h_remainder_24⟩ := hE N n χ t₀ Ψ (hχ t₀ ht₀) hfr_witness.2.2 cont_diff_eventually
  have h_infimum_eq : Ψ t₀ = C.infimum_of_admissible_values δ y := by
    simp only [hΨ, hψ', hw t₀ ht₀]; ring
  have h_phi_infimum_eq : φ' y = C.infimum_of_admissible_values δ y := by rw [h_remainder_24.self_of_nhds, h_infimum_eq]
  have hW : ∀ᶠ s in 𝓝 t₀, s ∈ U ∧ φ' (χ s) = Ψ s ∧ (w - ψ) s ≤ (w - ψ) t₀ :=
    (show ∀ᶠ s in 𝓝 t₀, s ∈ U from hU.mem_nhds ht₀).and (h_remainder_24.and hmax)
  have aeval_height_bound_height_valuation_bounds : ∀ᶠ z in 𝓝[C.cone_set] y, ∀ η > 0, ∃ φ, C.global_good_frame_hypothesis δ φ ∧ φ z < φ' z + η := by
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
  obtain ⟨term_rbidka, h_det_scaling, h_det_result⟩ := pair_determinant_scaling_identity hG C.toPair (fderiv ℂ χ t₀) hb₀ h_eventually_2 M det_bound_divisibility
  have hsup : C.good_frame_exists δ φ' y := by
    refine ⟨fun j => ∑ k, M j k • c t₀ k, term_rbidka, ?_, ?_⟩
    · have heq : ∀ᶠ s in 𝓝 t₀, φ' (χ s) + potential_function_definition C.toPair δ χ c g s = ψ' s := by
        filter_upwards [h_remainder_24] with s hs
        rw [hs]; simp only [hΨ]; ring
      calc ∑ j, C.submodule_x δ φ' y (eval_polynomial_family C.field y (∑ k, M j k • c t₀ k)) = ∑ j, complex_hessian_quadratic_form_main_multivariable_approximation ψ t₀ (M j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [h_det_scaling j, directional_derivative_identity_cone_bound_implication_chain hL hG hF hU hχ hc hg hbg h_phi_exists_3 psi_smooth ht₀ heq (M j)]
            exact second_deriv_const_add ψ (w t₀ - ψ t₀) t₀ (M j)
        _ < n := hlt
    · rw [h_det_result, h_phi_infimum_eq]
      have hP : 0 ≤ squared_norm_sum_main_multivariable_approximation y ^ ((n + 1) * (C.k + 1)) := pow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) _
      have exp_nilpotent_intertiner : Real.exp (-C.infimum_of_admissible_values δ y) ≤ Real.exp D :=
        Real.exp_le_exp.2 (by linarith [support_function_lower_bound_by_D hS hn hD])
      have h1 : Real.exp (-C.infimum_of_admissible_values δ y) * squared_norm_sum_main_multivariable_approximation y ^ ((n + 1) * (C.k + 1)) ≤
          Real.exp D * squared_norm_sum_main_multivariable_approximation y ^ ((n + 1) * (C.k + 1)) :=
        mul_le_mul_of_nonneg_right exp_nilpotent_intertiner hP
      have h2 : κ * (Real.exp D * squared_norm_sum_main_multivariable_approximation y ^ ((n + 1) * (C.k + 1))) <
          κ * (‖M.det‖ ^ 2 * gram_matrix_of_function (C.weierstrass_triple y (c t₀))) := by
        have hG₀ : 0 < gram_matrix_of_function (C.weierstrass_triple y (c t₀)) := ((hG C.P (n + 1)).1 _).2.1.2 hb₀.2
        have h3 := mul_lt_mul_of_pos_right hM hG₀
        rw [← mul_assoc]
        linarith
      linarith [lt_of_mul_lt_mul_left h2 hκ.le]
  obtain ⟨φ, hφ, h_cone_near_bound⟩ := h_meet_step N n C δ φ' y hn h_phi_exists_3 hsup aeval_height_bound_height_valuation_bounds
  have := support_function_lower_bound_cone_bound_implication_chain hD hφ
  linarith

theorem main_result_prop_chain_c : prop_chain_c_implication := by
  intro hL hG hC hE hF hS h_meet_step N n C δ U χ c g w hn hU hχ hc hg hw
  have hfr : ∀ t ∈ U, C.matrix_submodule_retraction (χ t) (analytic_jacobian_extension χ t) ∧ C.polynomial_basis_property (χ t) (c t) ∧
      (∀ j, eval_polynomial_family C.field (χ t) (c t j) = fderiv ℂ χ t (pigeonhole_large_coordinate j)) ∧ g t ≠ 0 :=
    fun t ht => ⟨(hw t ht).1, (hw t ht).2.1, (hw t ht).2.2.1, (hw t ht).2.2.2.1⟩
  have hw' : ∀ t ∈ U, w t = potential_function_definition C.toPair δ χ c g t + C.infimum_of_admissible_values δ (χ t) := by
    intro t ht; rw [(hw t ht).2.2.2.2.1]; simp only [Pair.weighted_log_potential, potential_function_definition]; ring
  have hcont : ∀ t ∈ U, ContinuousAt (potential_function_definition C.toPair δ χ c g) t := fun t ht =>
    (contdiff_log_determinant hG hχ hc hg ht (hfr t ht).2.1 (hfr t ht).2.2.2).continuousAt
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ t ∈ U, ∃ D, ∀ᶠ s in 𝓝 t, s ∈ U ∧ ∀ φ, C.global_good_frame_hypothesis δ φ → -D ≤ φ (χ s) := by
    intro t ht
    obtain ⟨D, hD⟩ := (hw t ht).2.2.2.2.2
    exact ⟨D, (show ∀ᶠ s in 𝓝 t, s ∈ U from hU.mem_nhds ht).and hD⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht a ha
    obtain ⟨D, hD⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure t ht
    obtain ⟨φ, hφ, h_cone_near_bound⟩ := exists_cone_function_near_bound hS hn (χ t) (sub_pos.2 ha)
    have h_chi_ne_zero : χ t ≠ 0 := (hfr t ht).1.1.1
    have hφc : ContinuousAt (fun s => φ (χ s)) t :=
      (hφ.1.1.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds h_chi_ne_zero)).comp (hχ t ht).continuousAt
    have hk : potential_function_definition C.toPair δ χ c g t + φ (χ t) < a := by rw [hw' t ht] at h_cone_near_bound; linarith
    have aeval_height_bound_height_valuation_bounds := ((hcont t ht).add hφc).eventually (eventually_lt_nhds hk)
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [aeval_height_bound_height_valuation_bounds, hD] with s hs h_pow
    simp only [Pi.add_apply] at hs
    rw [hw' s h_pow.1]
    linarith [support_function_lower_bound_cone_bound_implication_chain h_pow.2 hφ]
  · intro t ht
    obtain ⟨D, hD⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure t ht
    refine ⟨potential_function_definition C.toPair δ χ c g t - 1 - D, ?_⟩
    filter_upwards [hD, (hcont t ht).eventually (eventually_gt_nhds (sub_one_lt (potential_function_definition C.toPair δ χ c g t)))]
      with s h_pow hs
    rw [hw' s h_pow.1]
    linarith [support_function_lower_bound_by_D hS hn h_pow.2]
  · intro t ht
    obtain ⟨D, hD⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure t ht
    have hG₀ : 0 < gram_matrix_of_function (C.weierstrass_triple (χ t) (c t)) := ((hG C.P (n + 1)).1 _).2.1.2 (hfr t ht).2.1.2
    have analytic_at_squared_norm : 0 < squared_norm_sum_main_multivariable_approximation (χ t) := norm_pos_on_sphere (hfr t ht).1.1.1
    set κ := gram_matrix_of_function (C.weierstrass_triple (χ t) (c t)) / (2 * (Real.exp D * squared_norm_sum_main_multivariable_approximation (χ t) ^ ((n + 1) * (C.k + 1)))) with kappa_def
    have hκ : 0 < κ := by positivity
    have hqt : 0 < gram_matrix_of_function (C.weierstrass_triple (χ t) (c t)) - κ * (Real.exp D * squared_norm_sum_main_multivariable_approximation (χ t) ^ ((n + 1) * (C.k + 1))) := by
      have h_kappa_exp_eq : κ * (Real.exp D * squared_norm_sum_main_multivariable_approximation (χ t) ^ ((n + 1) * (C.k + 1))) = gram_matrix_of_function (C.weierstrass_triple (χ t) (c t)) / 2 := by
        rw [kappa_def]; field_simp
      linarith
    have hqc : ContinuousAt (fun s => gram_matrix_of_function (C.weierstrass_triple (χ s) (c s)) -
        κ * (Real.exp D * squared_norm_sum_main_multivariable_approximation (χ s) ^ ((n + 1) * (C.k + 1)))) t :=
      (norm_function_smooth_infinite.continuous.continuousAt.comp (analytic_at_pair_apply C.toPair (hχ t ht) (hc t ht)).continuousAt).sub
        (continuousAt_const.mul (continuousAt_const.mul
          ((norm_sq_smooth.continuous.continuousAt.comp (hχ t ht).continuousAt).pow _)))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hD.and (hqc.eventually (eventually_gt_nhds hqt)))
    refine ⟨r, hr, κ, hκ, ?_⟩
    intro s hs ψ hψ hmax
    obtain ⟨⟨hsU, h_pow⟩, hsq⟩ := hball hs
    exact schwarz_lemma_bound_cone_bound_implication_chain hL hG hC hE hF hS h_meet_step hn hU hχ hc hg hfr hw' hsU h_pow hκ
      (by simp at hsq; linarith) hψ hmax

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain
