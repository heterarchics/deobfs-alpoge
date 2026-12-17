import Proofs.viscosity_solution_equiv

noncomputable section

open Topology

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.implicit_function_roots_2.polynomial_analyticity_split

variable {n : ℕ}

theorem analytic_at_mv_poly_eval (f : MvPolynomial (Fin n) ℂ) (ξ : complex_vector_main_multivariable_approximation n) :
    AnalyticAt ℂ (fun ξ : complex_vector_main_multivariable_approximation n => MvPolynomial.eval ξ f) ξ := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.fun_add hq
  | mul_X p i hp =>
    have hi : AnalyticAt ℂ (fun ξ : complex_vector_main_multivariable_approximation n => ξ i) ξ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt ξ
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.fun_mul hi

theorem composed_polynomial_analytic (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : complex_vector_main_multivariable_approximation n × ℂ) :
    AnalyticAt ℂ (ring_hom_from_pq S) p := by
  have h : ring_hom_from_pq S = fun p : complex_vector_main_multivariable_approximation n × ℂ =>
      ∑ i ∈ Finset.range (S.natDegree + 1), MvPolynomial.eval p.1 (S.coeff i) * p.2 ^ i := by
    funext p
    simp [ring_hom_from_pq, Polynomial.eval₂_eq_sum_range]
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact ((analytic_at_mv_poly_eval (S.coeff i) p.1).comp analyticAt_fst).mul (analyticAt_snd.pow i)

private def split_continuous_linear_map : complex_vector_main_multivariable_approximation (n + 1) →L[ℂ] complex_vector_main_multivariable_approximation n × ℂ :=
  (ContinuousLinearMap.pi fun i : Fin n => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i.succ).prod
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) 0)

private theorem split_map_applies_tail_and_head (q : complex_vector_main_multivariable_approximation (n + 1)) : split_continuous_linear_map q = (Fin.tail q, q 0) := rfl

theorem eval_tail_analytic (f : MvPolynomial (Fin n) ℂ) (q : complex_vector_main_multivariable_approximation (n + 1)) :
    AnalyticAt ℂ (fun q : complex_vector_main_multivariable_approximation (n + 1) => MvPolynomial.eval (Fin.tail q) f) q := by
  have ht : AnalyticAt ℂ (fun q : complex_vector_main_multivariable_approximation (n + 1) => Fin.tail q) q :=
    (ContinuousLinearMap.pi fun i : Fin n =>
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i.succ).analyticAt q
  exact (analytic_at_mv_poly_eval f (Fin.tail q)).comp ht

theorem composed_split_analytic (S : Polynomial (MvPolynomial (Fin n) ℂ)) (q : complex_vector_main_multivariable_approximation (n + 1)) :
    AnalyticAt ℂ (fun q : complex_vector_main_multivariable_approximation (n + 1) => ring_hom_from_pq S (Fin.tail q, q 0)) q := by
  have h := (composed_polynomial_analytic S (split_continuous_linear_map q)).comp (split_continuous_linear_map.analyticAt q)
  simpa [Function.comp_def, split_map_applies_tail_and_head] using h

theorem cont_diff_at_one_of_multivariate_poly (S : Polynomial (MvPolynomial (Fin n) ℂ)) (p : complex_vector_main_multivariable_approximation n × ℂ) :
    ContDiffAt ℂ 1 (ring_hom_from_pq S) p :=
  (composed_polynomial_analytic S p).contDiffAt

theorem has_deriv_at_nonzero_under_vanishing (Z : implicit_function_data_main_multivariable_approximation n) {ξ : complex_vector_main_multivariable_approximation n} {t : ℂ} (hΔ : MvPolynomial.eval ξ Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0)
    (ht : ring_hom_from_pq Z.eqn (ξ, t) = 0) : ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt (fun s => ring_hom_from_pq Z.eqn (ξ, s)) c t := by
  set p := Z.eqn.map (MvPolynomial.eval ξ) with hp
  have he : ∀ s, ring_hom_from_pq Z.eqn (ξ, s) = p.eval s := fun s => by simp [ring_hom_from_pq, hp, Polynomial.eval_map]
  refine ⟨p.derivative.eval t, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := Z.bezout_identity_for_norm_derivative
    intro h0
    have h1 := congrArg (fun r => Polynomial.eval₂ (MvPolynomial.eval ξ) t r) hab
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h1
    have h2 : Polynomial.eval₂ (MvPolynomial.eval ξ) t Z.eqn = 0 := ht
    have h3 : Polynomial.eval₂ (MvPolynomial.eval ξ) t (Polynomial.derivative Z.eqn) = p.derivative.eval t := by
      rw [hp, Polynomial.derivative_map, Polynomial.eval_map]
    rw [h2, h3, h0] at h1
    exact hΔ (by simpa using h1.symm)
  · have : (fun s => ring_hom_from_pq Z.eqn (ξ, s)) = fun s => p.eval s := funext he
    rw [this]
    exact p.hasDerivAt t

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.implicit_function_roots_2.polynomial_analyticity_split
