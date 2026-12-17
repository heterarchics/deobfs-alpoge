import Proofs.vanishing_order_approximability

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.local_biholomorphism_and_approximability
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {n : ℕ}

private theorem poly_eval2_differentiable_polynomial_growth_lipschitz (Q : Polynomial (MvPolynomial (Fin n) ℂ)) :
    Differentiable ℂ fun z : complex_vector_main_multivariable_approximation n × ℂ => Q.eval₂ (MvPolynomial.eval z.1) z.2 := by
  simp only [Polynomial.eval₂_eq_sum_range]
  exact Differentiable.fun_sum fun k _ =>
    ((multivariate_polynomial_differentiable _).comp differentiable_fst).mul (differentiable_snd.pow k)

private theorem poly_eval2_fderiv_formula (Q : Polynomial (MvPolynomial (Fin n) ℂ)) (a : complex_vector_main_multivariable_approximation n) (s w : ℂ) :
    fderiv ℂ (fun z : complex_vector_main_multivariable_approximation n × ℂ => Q.eval₂ (MvPolynomial.eval z.1) z.2) (a, s) (0, w) =
      w * Q.derivative.eval₂ (MvPolynomial.eval a) s := by
  have h1 := (poly_eval2_differentiable_polynomial_growth_lipschitz Q (a, s)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s a).prodMk (hasDerivAt_id s))
  have h2 := (Q.map (MvPolynomial.eval a)).hasDerivAt s
  simp only [Polynomial.derivative_map, Polynomial.eval_map] at h2
  rw [← h1.unique h2, ← smul_eq_mul, ← map_smul]
  simp

theorem implicit_function_jacobian_nonsingular {T : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n} {ξ : complex_vector_main_multivariable_approximation n} (hT : DifferentiableAt ℂ T ξ)
    (Q : Fin n → Polynomial (MvPolynomial (Fin n) ℂ))
    (h₀ : ∀ j, ∀ᶠ ζ in 𝓝 ξ, (Q j).eval₂ (MvPolynomial.eval (T ζ)) (ζ j) = 0)
    (h₁ : ∀ j, (Q j).derivative.eval₂ (MvPolynomial.eval (T ξ)) (ξ j) ≠ 0) : (fderiv ℂ T ξ).det ≠ 0 := by
  intro det_bound_divisibility
  refine LinearMap.det_eq_zero_iff_ker_ne_bot.1 det_bound_divisibility (LinearMap.ker_eq_bot'.2 fun v fatou_component => funext fun j => ?_)
  have hP : HasFDerivAt (fun ζ : complex_vector_main_multivariable_approximation n => (T ζ, ζ j))
      ((fderiv ℂ T ξ).prod (ContinuousLinearMap.proj j)) ξ := hT.hasFDerivAt.prodMk (hasFDerivAt_apply j ξ)
  have h0 : HasFDerivAt (fun ζ : complex_vector_main_multivariable_approximation n => (Q j).eval₂ (MvPolynomial.eval (T ζ)) (ζ j)) (0 : complex_vector_main_multivariable_approximation n →L[ℂ] ℂ) ξ :=
    (hasFDerivAt_const (0 : ℂ) ξ).congr_of_eventuallyEq (h₀ j)
  have h1 := HasFDerivAt.comp (f := fun ζ : complex_vector_main_multivariable_approximation n => (T ζ, ζ j)) ξ
    (poly_eval2_differentiable_polynomial_growth_lipschitz (Q j) (T ξ, ξ j)).hasFDerivAt hP
  have h2 := h1.unique h0
  have h3 := DFunLike.congr_fun h2 v
  have hv' : fderiv ℂ T ξ v = 0 := fatou_component
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply, hv',
    poly_eval2_fderiv_formula, zero_apply] at h3
  exact (mul_eq_zero.1 h3).resolve_right (h₁ j)

theorem exists_nonsingular_sigma {X : Type} [TopologicalSpace X] {U : structure_with_polynomial_data X n} {f : Fin n → X → ℂ} {h : X → ℂ}
    (sh : covering_basic_properties) (al : hypothesis_bundle_discriminant_height_main) (hU : U.connected_branch_chart) (hf : ∀ i, U.polynomial_growth_holomorphic (f i)) (hh : U.polynomial_growth_holomorphic h)
    (hi : U.Indep f h) : ∃ O σ, U.local_section O σ ∧ ∃ ξ ∈ O, h (σ ξ) ≠ 0 ∧
      (fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ).det ≠ 0 := by
  have H : ∀ j, ∃ Q : Polynomial (MvPolynomial (Fin n) ℂ),
      (∀ x ∈ U.Ω, h x ≠ 0 → Q.eval₂ (MvPolynomial.eval fun i => f i x / h x) (U.p x j) = 0) ∧
      ∃ x ∈ U.Ω, h x ≠ 0 ∧ Q.derivative.eval₂ (MvPolynomial.eval fun i => f i x / h x) (U.p x j) ≠ 0 := fun j => by
    simpa using (al n X U h hU hh).2 f _ (fun _ => 1) hf hi (mvpoly_eval_preserves_differentiability (MvPolynomial.X j)) (regular_constant_function 1)
      (hU.2.nonempty.imp fun x hx => ⟨hx, one_ne_zero⟩)
  choose Q hQ hQ' using H
  have hp : ∀ j, U.polynomial_growth_holomorphic fun x => U.p x j := fun j => by simpa using mvpoly_eval_preserves_differentiability (U := U) (MvPolynomial.X j)
  choose N G hG hG' using fun j => eval_ratio_poly_of_mv_poly_admissible hf hh (hp j) (Q j).derivative
  obtain ⟨x₀, hx₀, h₀, -⟩ := hi 1 one_ne_zero
  obtain ⟨x, hx, kernel_nonzero⟩ := finite_nonzero_intersection sh hU (F := fun o : Option (Fin n) => o.elim h G)
    (fun o => by
      cases o with
      | none => exact hh.1
      | some j => exact (hG j).1)
    (fun o => by
      cases o with
      | none => exact ⟨x₀, hx₀, h₀⟩
      | some j =>
        obtain ⟨y, hy, hy0, hy'⟩ := hQ' j
        exact ⟨y, hy, (hG' j y hy hy0).trans_ne (mul_ne_zero (pow_ne_zero _ hy0) hy')⟩)
  obtain ⟨r, hr, σ, hσ, e⟩ := local_section_through_point sh hU.1 hx
  have hb := ball_mem_nhds (U.p x) hr
  have hx0 : h (σ (U.p x)) ≠ 0 := e.symm ▸ kernel_nonzero none
  have hd := (hh.1 _ _ hσ).differentiableAt hb
  refine ⟨_, σ, hσ, U.p x, mem_ball_self hr, hx0, implicit_function_jacobian_nonsingular
    (differentiableAt_pi.2 fun i => ?_) Q (fun j => ?_) fun j => ?_⟩
  · simp only [div_eq_mul_inv]
    exact (((hf i).1 _ _ hσ).differentiableAt hb).mul (hd.inv hx0)
  · filter_upwards [hb, hd.continuousAt.eventually_ne hx0] with ζ hζ h0
    simpa only [(hσ.2.2 ζ hζ).2] using hQ j _ (hσ.2.2 ζ hζ).1 h0
  · rw [e]
    exact right_ne_zero_of_mul ((hG' j x hx (kernel_nonzero none)).symm.trans_ne (kernel_nonzero (some j)))

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.local_biholomorphism_and_approximability
