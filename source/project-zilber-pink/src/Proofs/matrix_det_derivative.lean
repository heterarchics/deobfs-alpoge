import Mathlib
import Proofs.analytic_ode_continuation

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses

private theorem derivative_of_matrix_determinant_composition {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n]
    (c : (d → ℂ) → Matrix n n ℂ) (D : Set (d → ℂ)) (hc : matrix_analytic_on ℂ c D)
    (differentiability_of_matrix_determinant : ∀ w ∈ D, (c w).det ≠ 0) (a : ℂ → d → ℂ) (u : ℂ) (ha : AnalyticAt ℂ a u)
    (hu : a u ∈ D) :
    matrix_fderiv ℂ (fun t => c (a t)) u 1 = (∑ i, deriv (fun t => a t i) u • alternating_bilinear_form_siegel_parabolic_covering c i (a u)) * c (a u) := by
  have hinv : (c (a u))⁻¹ * c (a u) = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (differentiability_of_matrix_determinant _ hu))
  have hrhs : (∑ i, deriv (fun t => a t i) u • alternating_bilinear_form_siegel_parabolic_covering c i (a u)) * c (a u)
      = ∑ i, deriv (fun t => a t i) u • matrix_fderiv ℂ c (a u) (Pi.single i 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [alternating_bilinear_form_siegel_parabolic_covering, smul_mul_assoc, mul_assoc, hinv, mul_one]
  rw [hrhs]
  have hda : DifferentiableAt ℂ a u := ha.differentiableAt
  have boolean_component_weight : fderiv ℂ a u 1 = ∑ i, deriv (fun t => a t i) u • (Pi.single i 1 : d → ℂ) := by
    rw [fderiv_apply_one_eq_deriv]
    ext k
    rw [deriv_pi (fun i => differentiableAt_pi.1 hda i)]
    simp [Finset.sum_apply, Pi.single_apply]
  ext p q
  have hg : DifferentiableAt ℂ (fun y => c y p q) (a u) := (hc p q (a u) hu).differentiableAt
  have hcomp : (fun y => c (a y) p q) = (fun y => c y p q) ∘ a := rfl
  simp only [matrix_fderiv, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hcomp, fderiv_comp u hg hda, ContinuousLinearMap.comp_apply, boolean_component_weight, map_sum]
  simp [map_smul]

theorem main_result_alias_3 : main_theorem_hypotheses_a_symmetric_matrix_foundation := by
  intro extension_defect threshold_bound_indexing_construction d n _ _ _ _ c D _ hc differentiability_of_matrix_determinant
  obtain ⟨h1, h2, h3⟩ := extension_defect ℂ (d → ℂ) D
  have hom : ∀ i, alternating_bilinear_form_siegel_parabolic_covering c i = fun w => matrix_fderiv ℂ c w (Pi.single i 1) * (c w)⁻¹ := fun _ => rfl
  have h_inv_analytic : matrix_analytic_on ℂ (fun w => (c w)⁻¹) D := (h3 n c hc).2.2 differentiability_of_matrix_determinant
  refine ⟨fun i => ?_, fun w hw i j => ?_, fun a u ha hu => derivative_of_matrix_determinant_composition c D hc differentiability_of_matrix_determinant a u ha hu⟩
  · rw [hom]
    exact (h1 n n n _ _ (h2 n n c hc (Pi.single i 1)).1 h_inv_analytic).1
  · have h_aeval_eq_submodule : matrix_analytic_on ℂ c {w} := fun p q x hx => by
      rw [Set.mem_singleton_iff.1 hx]
      exact hc p q w hw
    have key : ∀ k l : d, matrix_fderiv ℂ (alternating_bilinear_form_siegel_parabolic_covering c l) w (Pi.single k 1) =
        matrix_fderiv ℂ (fun y => matrix_fderiv ℂ c y (Pi.single l 1)) w (Pi.single k 1) * (c w)⁻¹ -
          alternating_bilinear_form_siegel_parabolic_covering c l w * alternating_bilinear_form_siegel_parabolic_covering c k w := by
      intro k l
      rw [hom l, (h1 n n n _ _ (h2 n n c hc (Pi.single l 1)).1 h_inv_analytic).2 w hw (Pi.single k 1),
        (threshold_bound_indexing_construction ℂ (d → ℂ) n c w (Pi.single k 1) h_aeval_eq_submodule (differentiability_of_matrix_determinant w hw)).1]
      simp only [alternating_bilinear_form_siegel_parabolic_covering]
      noncomm_ring
    rw [key i j, key j i, (h2 n n c hc (Pi.single j 1)).2 w hw (Pi.single i 1)]
    noncomm_ring

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
