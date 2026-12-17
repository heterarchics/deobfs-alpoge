import Proofs.fiber_bijection_interpolation
import Proofs.analytic_root_function
import Proofs.polynomial_growth_bound_3

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : integral_data k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}

theorem mvpoly_complex_growth_bound (Q : MvPolynomial (Fin 1) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖MvPolynomial.eval ξ Q‖ ≤ C * (1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation ξ) ^ Q.totalDegree := by
  refine ⟨∑ m ∈ Q.support, ‖Q.coeff m‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  have h0 : ‖ξ 0‖ ≤ 1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation ξ := by
    rw [main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation, Fin.sum_univ_one]
    nlinarith [sq_nonneg (‖ξ 0‖ - 1)]
  have h1 : 1 ≤ 1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation ξ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine norm_sum_le_of_le _ fun m hm => ?_
  rw [norm_mul, Fin.prod_univ_one, norm_pow]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h0 _).trans ?_) (norm_nonneg _)
  exact pow_le_pow_right₀ h1 ((MvPolynomial.monomial_le_degreeOf 0 hm).trans (MvPolynomial.degreeOf_le_totalDegree Q 0))

theorem good_parametrization_structure.V_smoothness_transfer (H : good_parametrization_structure φ f b u x) (Δ : MvPolynomial (Fin 1) ℂ) (y : B) :
    (convex_hull_of_map u Δ).monodromy_around_circle fun z => x z y := by
  intro O σ hσ
  obtain ⟨N, hN, hP⟩ := H.division_elimination_bound
  obtain ⟨P, hP⟩ := hP y
  have hc : ∀ ξ ∈ O, σ ξ ∈ u.def_X univ := fun ξ hξ => (hσ.2.2 ξ hξ).1
  have h1 : ∀ ξ ∈ O, (σ ξ).1 = ξ 0 := fun ξ hξ => congrFun (hσ.2.2 ξ hξ).2 0
  have hp : ∀ q : ℂ[X], DifferentiableOn ℂ (fun ξ : main_multivariable_approximation.lifting_data_valuation_ring_axioms 1 => q.eval (ξ 0)) O := fun q =>
    (q.differentiable.comp (differentiable_apply 0)).differentiableOn
  have hN' : ∀ ξ ∈ O, N.eval (ξ 0) ≠ 0 := fun ξ hξ => h1 ξ hξ ▸ hN _ (hc ξ hξ).2.1
  refine ((DifferentiableOn.fun_sum (u := Finset.univ) fun (i : Fin k) _ =>
    (hp (P i)).mul ((discriminant_second_component_nonzero u Δ O σ hσ).pow (i : ℕ))).mul ((hp N).inv hN')).congr fun ξ hξ => ?_
  have := hP _ (hc ξ hξ)
  rw [h1 ξ hξ] at this
  exact (eq_mul_inv_iff_mul_eq₀ (hN' ξ hξ)).2 ((mul_comm _ _).trans this)

theorem good_parametrization_structure.integral_lift_vanishing (H : good_parametrization_structure φ f b u x) (Δ : MvPolynomial (Fin 1) ℂ) (y : B) :
    is_integral_over_adjoin u Δ fun z => x z y := by
  obtain ⟨C, N, hC, hy⟩ := H.basis.function_growth_bounds y
  obtain ⟨C', hC', hΔ⟩ := mvpoly_complex_growth_bound Δ
  have hz : ∀ z ∈ u.def_X univ, ‖x z y‖ ≤ C * (1 + ‖z.1‖ ^ 2) ^ N := fun z hz => (H.point z hz).1 ▸ hy (x z)
  refine ⟨⟨H.V_smoothness_transfer Δ y, N, C' ^ N * C, fun z hz' => ?_⟩, fun β => ⟨1, one_pos, C * (1 + (‖β‖ + 1) ^ 2) ^ N, ?_⟩⟩
  · have h1 := hΔ fun _ => z.1
    have h2 := hz z hz'
    change ‖MvPolynomial.eval (fun _ => z.1) Δ‖ ^ N * ‖x z y‖ ≤
      C' ^ N * C * (1 + main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation fun _ : Fin 1 => z.1) ^ (N * (Δ.totalDegree + 1))
    rw [main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation, Fin.sum_univ_one] at h1 ⊢
    calc _ ≤ (C' * (1 + ‖z.1‖ ^ 2) ^ Δ.totalDegree) ^ N * (C * (1 + ‖z.1‖ ^ 2) ^ N) := by gcongr
      _ = _ := by ring
  · intro z hz'
    have h1 : ‖z.1‖ ≤ ‖β‖ + 1 := norm_le_of_mem_closedBall (ball_subset_closedBall hz'.1)
    refine (hz z ⟨trivial, hz'.2⟩).trans ?_
    gcongr

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
