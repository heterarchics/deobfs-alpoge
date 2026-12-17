import Proofs.cone_bound_implication_chain

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.constrained_energy_smoothness

open bounded_height_framework.main_multivariable_approximation bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain

variable {N n : ℕ}

private lemma linearity_constrained_energy_smoothness {f g h : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z)
    (hh : ContDiffAt ℝ 2 h z) (a b : ℝ) (v : ℂ) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun t => a * f t - b * g t + h t) z v = a * complex_hessian_quadratic_form_main_multivariable_approximation f z v - b * complex_hessian_quadratic_form_main_multivariable_approximation g z v + complex_hessian_quadratic_form_main_multivariable_approximation h z v := by
  have hd : ∀ᶠ t in 𝓝 z, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ h t := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp), hh.eventually (by simp)] with t h1 h2 h3
    exact ⟨h1.differentiableAt (by norm_num), h2.differentiableAt (by norm_num),
      h3.differentiableAt (by norm_num)⟩
  have heq : fderiv ℝ (fun t => a * f t - b * g t + h t) =ᶠ[𝓝 z]
      fun t => a • fderiv ℝ f t - b • fderiv ℝ g t + fderiv ℝ h t := by
    filter_upwards [hd] with t ⟨h1, h2, h3⟩
    exact (((h1.hasFDerivAt.const_mul a).sub (h2.hasFDerivAt.const_mul b)).add h3.hasFDerivAt).fderiv
  have hF : ∀ {k : ℂ → ℝ}, ContDiffAt ℝ 2 k z → DifferentiableAt ℝ (fderiv ℝ k) z := fun hk =>
    (hk.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  have h2 : fderiv ℝ (fun t => a • fderiv ℝ f t - b • fderiv ℝ g t + fderiv ℝ h t) z =
      a • fderiv ℝ (fderiv ℝ f) z - b • fderiv ℝ (fderiv ℝ g) z + fderiv ℝ (fderiv ℝ h) z :=
    ((((hF hf).hasFDerivAt.const_smul a).sub ((hF hg).hasFDerivAt.const_smul b)).add (hF hh).hasFDerivAt).fderiv
  rw [heq.fderiv_eq, h2]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

private lemma norm_preserves_c2_smoothness {k : ℕ} {B : ℂ → Fin k → complex_vector_main_multivariable_approximation N} {z : ℂ} (hB : ContDiffAt ℝ 2 B z) :
    ContDiffAt ℝ 2 (fun t => gram_matrix_of_function (B t)) z := by
  have hc : ∀ a i, ContDiffAt ℝ 2 (fun t => B t a i) z := fun a i =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hB a) i
  have hs : ∀ a i, ContDiffAt ℝ 2 (fun t => star (B t a i)) z := fun a i =>
    (Complex.conjCLE.contDiff.contDiffAt).comp z (hc a i)
  have hm : ∀ a b, ContDiffAt ℝ 2 (fun t => star (B t a) ⬝ᵥ B t b) z := fun a b => by
    simp only [dotProduct, Pi.star_apply]
    exact ContDiffAt.sum fun i _ => (hs a i).mul (hc b i)
  unfold gram_matrix_of_function
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
  refine (Complex.reCLM.contDiff.contDiffAt).comp z (ContDiffAt.sum fun σ _ => ?_)
  exact contDiffAt_const.mul (contDiffAt_prod fun i _ => hm _ _)

private lemma norm_pos_on_sphere {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private lemma log_squared_norm_c2_smooth_at_nonzero {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) : ContDiffAt ℝ 2 (fun w => Real.log (squared_norm_sum_main_multivariable_approximation w)) y := by
  have h : ContDiffAt ℝ 2 (fun w : complex_vector_main_multivariable_approximation N => squared_norm_sum_main_multivariable_approximation w) y := by
    unfold squared_norm_sum_main_multivariable_approximation
    exact ContDiffAt.sum fun i _ => (contDiffAt_pi.1 contDiffAt_id i).norm_sq (𝕜 := ℂ)
  exact h.log (norm_pos_on_sphere hy).ne'

private lemma analytic_at_pair_apply (C : Pair N n) {X : ℂ → complex_vector_main_multivariable_approximation N} {c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R} {z : ℂ}
    (hX : AnalyticAt ℂ X z) (hc : AnalyticAt ℂ c z) : AnalyticAt ℂ (fun t => C.weierstrass_triple (X t) (c t)) z := by
  have h_not_in_ideal_4 : ∀ i, AnalyticAt ℂ (fun t => X t i) z := analyticAt_pi_iff.1 hX
  have coefficients_realizable_as_mvpolynomials : ∀ p : MvPolynomial (Fin N) ℂ, AnalyticAt ℂ (fun t => MvPolynomial.eval (X t) p) z := fun p => by
    simpa [MvPolynomial.coe_aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial (A := ℂ) h_not_in_ideal_4 p
  have hci : ∀ j i, AnalyticAt ℂ (fun t => c t j i) z := fun j =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hc j)
  refine analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.2 fun l => ?_
  induction a using Fin.cases with
  | zero => simpa [Pair.weierstrass_triple] using coefficients_realizable_as_mvpolynomials (C.euler l)
  | succ j =>
    simp only [Pair.weierstrass_triple, Fin.cons_succ, eval_polynomial_family]
    convert Finset.analyticAt_sum Finset.univ fun i _ => (hci j i).mul (coefficients_realizable_as_mvpolynomials (C.value i l)) using 1
    ext t
    simp [Finset.sum_apply]

theorem C_contDiff_and_deriv (hL : second_derivative_axioms) (h_weight_bound_6 : weight_bound_properties) (C : kahler_pair N n) (δ : ℝ) {φ : complex_vector_main_multivariable_approximation N → ℝ}
    (hφ : smooth_scale_invariant φ) (X : ℂ → complex_vector_main_multivariable_approximation N) (c : ℂ → Fin n → complex_vector_main_multivariable_approximation C.R) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hc : AnalyticAt ℂ c z) (hB : ∀ᶠ t in 𝓝 z, C.polynomial_basis_property (X t) (c t)) :
    ContDiffAt ℝ 2 (fun t => C.weighted_log_potential δ φ (X t) (c t)) z ∧
      complex_hessian_quadratic_form_main_multivariable_approximation (fun t => C.weighted_log_potential δ φ (X t) (c t)) z 1 = C.submodule_x δ φ (X z) (deriv X z) := by
  have hB0 := hB.self_of_nhds
  have h_xc_apply : X z ≠ 0 := hB0.1.1
  have hXR : ContDiffAt ℝ 2 X z := (hX.contDiffAt (n := 2)).restrict_scalars ℝ
  have is_valuation_ring : ContDiffAt ℝ 2 (fun t => C.weierstrass_triple (X t) (c t)) z :=
    ((analytic_at_pair_apply C.toPair hX hc).contDiffAt (n := 2)).restrict_scalars ℝ
  have gram_det_result : 0 < gram_matrix_of_function (C.weierstrass_triple (X z) (c z)) := ((h_weight_bound_6 C.P (n + 1)).1 _).2.1.2 hB0.2
  have h1 : ContDiffAt ℝ 2 (fun t => Real.log (gram_matrix_of_function (C.weierstrass_triple (X t) (c t)))) z :=
    (norm_preserves_c2_smoothness is_valuation_ring).log gram_det_result.ne'
  have nonvanishing_log_representation : ContDiffAt ℝ 2 (fun w => Real.log (squared_norm_sum_main_multivariable_approximation w)) (X z) := log_squared_norm_c2_smooth_at_nonzero h_xc_apply
  have h2 : ContDiffAt ℝ 2 (fun t => Real.log (squared_norm_sum_main_multivariable_approximation (X t))) z := nonvanishing_log_representation.comp z hXR
  have hφ2 : ContDiffAt ℝ 2 φ (X z) :=
    (hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds h_xc_apply)).of_le (by simp)
  have h3 : ContDiffAt ℝ 2 (fun t => φ (X t)) z := hφ2.comp z hXR
  have h_energy_eq : (fun t => C.weighted_log_potential δ φ (X t) (c t)) = fun t =>
      (1 + δ) * Real.log (gram_matrix_of_function (C.weierstrass_triple (X t) (c t))) -
        (((n : ℝ) + 1) * ((C.k : ℝ) + 1) - δ) * Real.log (squared_norm_sum_main_multivariable_approximation (X t)) + φ (X t) := rfl
  refine ⟨?_, ?_⟩
  · rw [h_energy_eq]
    exact ((contDiffAt_const.mul h1).sub (contDiffAt_const.mul h2)).add h3
  · rw [h_energy_eq, linearity_constrained_energy_smoothness h1 h2 h3]
    have e1 := C.valuation_membership_property_perturbed_var_map_bounds.2.2 X c z hX hc hB
    have e2 : complex_hessian_quadratic_form_main_multivariable_approximation (fun t => Real.log (squared_norm_sum_main_multivariable_approximation (X t))) z 1 = normalized_schur_complement (X z) (deriv X z) := by
      rw [show (fun t => Real.log (squared_norm_sum_main_multivariable_approximation (X t))) = (fun w => Real.log (squared_norm_sum_main_multivariable_approximation w)) ∘ X from rfl,
        hL.2.1 ℂ (complex_vector_main_multivariable_approximation N) _ X z 1 nonvanishing_log_representation hX]
      exact (((h_weight_bound_6 N 0).2 (X z) h_xc_apply).2 _).1
    have eval_rename_sum_inr_eq_aeval_map : complex_hessian_quadratic_form_main_multivariable_approximation (fun t => φ (X t)) z 1 = complex_hessian_quadratic_form_main_multivariable_approximation φ (X z) (deriv X z) := by
      rw [show (fun t => φ (X t)) = φ ∘ X from rfl, hL.2.1 ℂ (complex_vector_main_multivariable_approximation N) _ X z 1 hφ2 hX]
      rfl
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
    rfl

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.constrained_energy_smoothness
