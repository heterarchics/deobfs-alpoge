import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

section
open main_multivariable_approximation
open scoped ContDiff

theorem squared_norm_sum_smooth (m : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation m → ℝ) := by
  have h : (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation m → ℝ) = fun z => ∑ i, ‖z i‖ ^ 2 := rfl
  rw [h]
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

theorem nonnegativity_of_opaque_function {m : ℕ} (w : complex_vector_main_multivariable_approximation m) : 0 ≤ squared_norm_sum_main_multivariable_approximation w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem deriv_log_shift_main_implication_framework (δ : ℝ) :
    deriv (fun t : ℝ => Real.log (δ + t)) = fun t => (δ + t)⁻¹ := by
  funext t
  rw [deriv_comp_const_add Real.log δ t, Real.deriv_log]

theorem second_deriv_log_shift (δ t : ℝ) (h : δ + t ≠ 0) :
    deriv (deriv (fun t : ℝ => Real.log (δ + t))) t = -((δ + t) ^ 2)⁻¹ := by
  rw [deriv_log_shift_main_implication_framework]
  have h2 : HasDerivAt (fun s : ℝ => (δ + s)⁻¹) (-1 / (δ + t) ^ 2) t :=
    ((hasDerivAt_id' t).const_add δ).inv h
  rw [h2.deriv]
  ring

theorem cauchy_schwarz_inner_product {m : ℕ} (w u : complex_vector_main_multivariable_approximation m) :
    ‖star w ⬝ᵥ u‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation w * squared_norm_sum_main_multivariable_approximation u := by
  have h1 : ‖star w ⬝ᵥ u‖ ≤ ∑ i, ‖w i‖ * ‖u i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  calc ‖star w ⬝ᵥ u‖ ^ 2 ≤ (∑ i, ‖w i‖ * ‖u i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ i, ‖w i‖ ^ 2) * ∑ i, ‖u i‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem log_norm_composition_smoothness_and_derivative (hL : second_derivative_axioms) {n m : ℕ} (δ : ℝ) (hδ : 0 < δ) (g : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation m)
    (y : complex_vector_main_multivariable_approximation n) (hg : AnalyticAt ℂ g y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + squared_norm_sum_main_multivariable_approximation (g z))) y ∧ ∀ v,
      complex_hessian_quadratic_form_main_multivariable_approximation (fun z => Real.log (δ + squared_norm_sum_main_multivariable_approximation (g z))) y v =
        squared_norm_sum_main_multivariable_approximation (fderiv ℂ g y v) / (δ + squared_norm_sum_main_multivariable_approximation (g y)) -
          ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 / (δ + squared_norm_sum_main_multivariable_approximation (g y)) ^ 2 := by
  have hpos : ∀ w : complex_vector_main_multivariable_approximation m, δ + squared_norm_sum_main_multivariable_approximation w ≠ 0 := fun w => by
    have := nonnegativity_of_opaque_function w
    exact ne_of_gt (by linarith)
  have h_eval_product : ∀ (k : WithTop ℕ∞) (s : ℝ), δ + s ≠ 0 →
      ContDiffAt ℝ k (fun t : ℝ => Real.log (δ + t)) s := fun k s hs =>
    (contDiffAt_const.add contDiffAt_id).log hs
  have hF : ∀ (k : WithTop ℕ∞) (w : complex_vector_main_multivariable_approximation m),
      ContDiffAt ℝ k (fun w : complex_vector_main_multivariable_approximation m => Real.log (δ + squared_norm_sum_main_multivariable_approximation w)) w := fun k w =>
    (contDiffAt_const.add (squared_norm_sum_smooth m).contDiffAt).log (hpos w)
  have hcomp : (fun z => Real.log (δ + squared_norm_sum_main_multivariable_approximation (g z))) =
      (fun w : complex_vector_main_multivariable_approximation m => Real.log (δ + squared_norm_sum_main_multivariable_approximation w)) ∘ g := rfl
  constructor
  · have h_g_le_n_2 : ContDiffAt ℝ ∞ g y := hg.contDiffAt.restrict_scalars ℝ
    exact (hF ∞ (g y)).comp y h_g_le_n_2
  · intro v
    rw [hcomp, hL.2.1 (complex_vector_main_multivariable_approximation n) (complex_vector_main_multivariable_approximation m) _ g y v (hF 2 (g y)) hg]
    have h3 := hL.2.2.1 (complex_vector_main_multivariable_approximation m) (fun t : ℝ => Real.log (δ + t)) squared_norm_sum_main_multivariable_approximation (g y) (fderiv ℂ g y v)
      ((squared_norm_sum_smooth m).contDiffAt) (h_eval_product 2 _ (hpos (g y)))
    have h4 := hL.2.2.2 m (g y) (fderiv ℂ g y v)
    have h5 : (fun w : complex_vector_main_multivariable_approximation m => Real.log (δ + squared_norm_sum_main_multivariable_approximation w)) =
        (fun t : ℝ => Real.log (δ + t)) ∘ squared_norm_sum_main_multivariable_approximation := rfl
    rw [h5, h3, second_deriv_log_shift δ _ (hpos (g y)), deriv_log_shift_main_implication_framework, h4.1, h4.2]
    ring

theorem log_norm_composition_convexity (hL : second_derivative_axioms) {n : ℕ} (δ : ℝ) (hδ : 0 < δ) {ι : Type} [Fintype ι]
    (G : complex_vector_main_multivariable_approximation n → ι → ℂ) (y : complex_vector_main_multivariable_approximation n) (hG : ∀ i, AnalyticAt ℂ (fun z => G z i) y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + squared_norm_sum_main_multivariable_approximation (G z))) y ∧
      ∀ v, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation (fun z => Real.log (δ + squared_norm_sum_main_multivariable_approximation (G z))) y v := by
  set e := Fintype.equivFin ι
  set g : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation (Fintype.card ι) := fun z k => G z (e.symm k) with g_def
  have hg : AnalyticAt ℂ g y := AnalyticAt.pi fun k => hG (e.symm k)
  have hsum : (fun z => Real.log (δ + squared_norm_sum_main_multivariable_approximation (G z))) = fun z => Real.log (δ + squared_norm_sum_main_multivariable_approximation (g z)) := by
    funext z
    congr 2
    exact Fintype.sum_equiv e _ _ fun i => by simp [g_def]
  rw [hsum]
  obtain ⟨h1, h2⟩ := log_norm_composition_smoothness_and_derivative hL δ hδ g y hg
  refine ⟨h1, fun v => ?_⟩
  rw [h2 v]
  have hN := nonnegativity_of_opaque_function (g y)
  have hU := nonnegativity_of_opaque_function (fderiv ℂ g y v)
  have hcs := cauchy_schwarz_inner_product (g y) (fderiv ℂ g y v)
  have hD : 0 < δ + squared_norm_sum_main_multivariable_approximation (g y) := by linarith
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) hD]
  have hs : ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 ≤ (δ + squared_norm_sum_main_multivariable_approximation (g y)) * squared_norm_sum_main_multivariable_approximation (fderiv ℂ g y v) := by
    nlinarith
  calc ‖star (g y) ⬝ᵥ fderiv ℂ g y v‖ ^ 2 * (δ + squared_norm_sum_main_multivariable_approximation (g y))
      ≤ (δ + squared_norm_sum_main_multivariable_approximation (g y)) * squared_norm_sum_main_multivariable_approximation (fderiv ℂ g y v) * (δ + squared_norm_sum_main_multivariable_approximation (g y)) :=
        mul_le_mul_of_nonneg_right hs hD.le
    _ = squared_norm_sum_main_multivariable_approximation (fderiv ℂ g y v) * (δ + squared_norm_sum_main_multivariable_approximation (g y)) ^ 2 := by ring

theorem log_sq_norm_linear_smoothness_and_derivative (hL : second_derivative_axioms) {n : ℕ} (δ : ℝ) (hδ : 0 < δ) (l : complex_vector_main_multivariable_approximation n → ℂ)
    (y : complex_vector_main_multivariable_approximation n) (hl : AnalyticAt ℂ l y) :
    ContDiffAt ℝ ∞ (fun z => Real.log (δ + ‖l z‖ ^ 2)) y ∧ ∀ v,
      complex_hessian_quadratic_form_main_multivariable_approximation (fun z => Real.log (δ + ‖l z‖ ^ 2)) y v =
        δ * ‖fderiv ℂ l y v‖ ^ 2 / (δ + ‖l y‖ ^ 2) ^ 2 := by
  set g : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation 1 := fun z _ => l z with g_def
  have hg : AnalyticAt ℂ g y := AnalyticAt.pi fun _ => hl
  have hn : ∀ z, squared_norm_sum_main_multivariable_approximation (g z) = ‖l z‖ ^ 2 := fun z => by simp [squared_norm_sum_main_multivariable_approximation, g_def]
  have hsum : (fun z => Real.log (δ + ‖l z‖ ^ 2)) = fun z => Real.log (δ + squared_norm_sum_main_multivariable_approximation (g z)) := by
    funext z
    rw [hn]
  have hd : fderiv ℂ g y = ContinuousLinearMap.pi fun _ => fderiv ℂ l y :=
    fderiv_pi fun _ => hl.differentiableAt
  rw [hsum]
  obtain ⟨h1, h2⟩ := log_norm_composition_smoothness_and_derivative hL δ hδ g y hg
  refine ⟨h1, fun v => ?_⟩
  rw [h2 v, hn, hd]
  have hD : 0 < δ + ‖l y‖ ^ 2 := by positivity
  simp only [squared_norm_sum_main_multivariable_approximation, dotProduct, Fin.sum_univ_one, ContinuousLinearMap.pi_apply, Pi.star_apply,
    g_def, norm_mul, norm_star, mul_pow]
  field_simp
  ring

end

theorem base_implies_target_c : base_implies_target_c_2 := by
  intro K n y δ hδ
  exact ⟨fun ι _ G hG => log_norm_composition_convexity K.complex_hessian_quadratic_form_main_multivariable_approximation δ hδ G y hG,
    fun l hl => log_sq_norm_linear_smoothness_and_derivative K.complex_hessian_quadratic_form_main_multivariable_approximation δ hδ l y hl⟩

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
