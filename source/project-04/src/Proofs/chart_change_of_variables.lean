import Proofs.local_section_smoothness
import Proofs.integral_section_cong

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.chart_change_of_variables_cover
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {n : ℕ}

theorem complex_det_real_det_squared (A : complex_vector_main_multivariable_approximation n →L[ℂ] complex_vector_main_multivariable_approximation n) :
    ENNReal.ofReal |(A.restrictScalars ℝ).det| = ‖A.det‖ₑ ^ 2 := by
  have h : (A.restrictScalars ℝ).det = ‖A.det‖ ^ 2 := by
    have h₁ := LinearMap.det_restrictScalars (R := ℝ) (f := (A : complex_vector_main_multivariable_approximation n →ₗ[ℂ] complex_vector_main_multivariable_approximation n))
    rw [Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq] at h₁
    exact h₁
  rw [h, abs_of_nonneg (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem change_of_variables_formula_chart_change_of_variables_cover {T : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n} {O : Set (complex_vector_main_multivariable_approximation n)} (hO : IsOpen O) (hT : DifferentiableOn ℂ T O)
    (hi : InjOn T O) (G : complex_vector_main_multivariable_approximation n → ℝ≥0∞) :
    MeasurableSet (T '' O) ∧ ∫⁻ η in T '' O, G η = ∫⁻ ξ in O, ‖(fderiv ℂ T ξ).det‖ₑ ^ 2 * G (T ξ) := by
  have hd : ∀ ξ ∈ O, HasFDerivWithinAt T ((fderiv ℂ T ξ).restrictScalars ℝ) O ξ := fun ξ hξ =>
    ((hT.differentiableAt (hO.mem_nhds hξ)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  refine ⟨measurable_image_of_fderivWithin hO.measurableSet hd hi, ?_⟩
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hO.measurableSet hd hi]
  simp only [complex_det_real_det_squared]

theorem chart_change_of_variables {X : Type} [TopologicalSpace X] {U V : structure_with_polynomial_data X n} {J : X → ℂ} (h : U.graded_automorphism V J)
    {O : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → X} (hσ : U.local_section O σ) (hV : MapsTo σ O V.Ω) (hi : InjOn (V.p ∘ σ) O)
    {G : X → ℝ≥0∞} (hG : ∀ x ∉ σ '' O, G x = 0) : V.top_val G = U.top_val fun x => ‖J x‖ₑ ^ 2 * G x := by
  have hc : (step_indicator_diff_orthogonal_pair_lattice_steps U V).local_section O σ := ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨hV hξ, (hσ.2.2 ξ hξ).2⟩⟩
  have hT : DifferentiableOn ℂ (V.p ∘ σ) O := differentiableOn_pi.2 fun i => refinement_coordinate_smooth h i O σ hc
  obtain ⟨hm, he⟩ := change_of_variables_formula_chart_change_of_variables_cover hσ.1 hT hi fun η => G (σ (Function.invFunOn (V.p ∘ σ) O η))
  have hinv := hi.leftInvOn_invFunOn
  rw [integral_partition_of_unity (U := V) (σ := fun η => σ (Function.invFunOn (V.p ∘ σ) O η)) hm, he,
    integral_partition_of_unity hσ.1.measurableSet hσ.2.2]
  · refine setLIntegral_congr_fun hσ.1.measurableSet fun ξ hξ => ?_
    rw [hinv hξ, h.2.2.2.2.2.2 O σ hσ ξ hξ (hV hξ)]
  · intro x _ hx
    rw [hG x hx, mul_zero]
  · rintro _ ⟨ξ, hξ, rfl⟩
    rw [hinv hξ]
    exact ⟨hV hξ, rfl⟩
  · intro x _ hx
    refine hG x ?_
    rintro ⟨ξ, hξ, rfl⟩
    exact hx ⟨_, ⟨ξ, hξ, rfl⟩, by simp only; rw [hinv hξ]⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate.chart_change_of_variables_cover
