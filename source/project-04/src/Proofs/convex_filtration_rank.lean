import Proofs.fiberwise_integral_finiteness

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.noetherian_fiberwise_analysis

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

theorem convex_function_at_zero (l : entropy_admissibility) (X : Type) [TopologicalSpace X]
    (C : structure_with_polynomial_data X 1) (hC : C.valid_branch_chart) : C.quotient_index 0 = 0 := by
  set f : X → ℂ := fun x => MvPolynomial.eval (C.p x) (1 : MvPolynomial (Fin 1) ℂ) with hf
  have infimum_related_value : C.polynomial_growth_holomorphic f := (l.weakly_differentiable_of_norm_bounded 1 X C hC).1 1
  have kernel_nonzero : ∀ x ∈ C.Ω, f x ≠ 0 := fun x _ => by simp [f]
  have h := (l.degree X C hC).2.2.1 f infimum_related_value kernel_nonzero
  have h_sum_elim_eq : (fun x => Real.log (‖f x‖ ^ 2)) = (0 : X → ℝ) := by
    funext x
    simp [f]
  rwa [h_sum_elim_eq] at h

theorem cond_implication_l_noetherian_fiberwise_analysis_3 : cond_implication_l_noetherian_fiberwise_analysis_2 := by
  intro l hE X _ C B m hC hB hm
  obtain ⟨k, β, e, σ, r, h_log_bound_10⟩ := l.two_element_finset X C hC
  have h1 := hE X C k β e σ r B m hC h_log_bound_10 hB hm
  have h0 := hE X C k β e σ r 0 1 hC h_log_bound_10 (l.weakly_differentiable_of_norm_bounded 1 X C hC).2.2.2.2.2.1 le_rfl
  have hz := convex_function_at_zero l X C hC
  have hα : (0 : X → ℝ) + ((1 : ℕ) : ℝ) • C.α = C.α := by simp
  rw [hα, hz] at h0
  simp only [structure_with_polynomial_data.defect_of_curve]
  push_cast at h0 ⊢
  linarith

end bounded_height_framework.height_bound_conjectures_2.noetherian_fiberwise_analysis
