import Mathlib
import Proofs.theta_series_modular
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix

theorem nondegenerate_matrix_from_hypotheses_symmetric_matrix_foundation_3 : nondegenerate_matrix_from_hypotheses_symmetric_matrix_foundation_2 := by
  intro hb hd g v boolean_component_weight hy
  obtain ⟨y₀, hy₀⟩ := hy
  obtain ⟨h_log_height_bound_2, h_prod_bound⟩ := hb g
  let w : (topologically_generates g → ℚ) → (Fin g → ℂ) := fun y => tau_shifted_sum (sym v) fun i => (y i : ℂ)
  by_cases hs : Submodule.span ℂ (Set.range w) = ⊤
  · obtain ⟨b, hbs, h_deformation, hli⟩ := exists_linearIndependent ℂ (Set.range w)
    let B : Module.Basis b ℂ (Fin g → ℂ) := Module.Basis.mk hli (by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, h_deformation, hs])
    let e : b ≃ Fin g := B.indexEquiv (Pi.basisFun ℂ (Fin g))
    have hmem : ∀ a : Fin g, ∃ y, w y = (e.symm a : Fin g → ℂ) := fun a => hbs (e.symm a).2
    choose y hyw using hmem
    refine ⟨y, ?_⟩
    have hcols : LinearIndependent ℂ (of fun j a => w (y a) j).col := by
      have : (of fun j a => w (y a) j).col = fun a => ((e.symm a : b) : Fin g → ℂ) := by
        funext a j
        simp [Matrix.col_apply, hyw]
      rw [this]
      exact hli.comp _ e.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_cols_iff_isUnit.1 hcols)).ne_zero
  · exfalso
    obtain ⟨f, rational_in_zmultiples_implies_zero, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hs)
    have han : AnalyticOnNhd ℂ (fun y : topologically_generates g → ℂ => f (tau_shifted_sum (sym v) y)) Set.univ := by
      intro y _
      have hw : AnalyticAt ℂ (fun y : topologically_generates g → ℂ => tau_shifted_sum (sym v) y) y := by
        refine analyticAt_pi_iff.2 fun j => ?_
        exact ((h_prod_bound v boolean_component_weight y).2.1 j).comp (AnalyticAt.prod analyticAt_const analyticAt_id)
      exact (LinearMap.toContinuousLinearMap f).analyticAt _ |>.comp hw
    have house_zero_eq_zero_house_function_and_theta_polynomials := hd (topologically_generates g) _ han fun y => by
      exact hf (Submodule.subset_span ⟨y, rfl⟩)
    obtain ⟨t, ht⟩ : ∃ t, f t ≠ 0 := by
      obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 rational_in_zmultiples_implies_zero
      exact ⟨t, ht⟩
    let y₁ : topologically_generates g → ℂ := fun i => (y₀ i : ℂ)
    obtain ⟨κ, hκ, hshift⟩ := (h_prod_bound v boolean_component_weight y₁).2.2.2 t
    have h1 := house_zero_eq_zero_house_function_and_theta_polynomials (y₁ + fromRows (sym v) (1 : triplet_structure g) *ᵥ t)
    have h2 := house_zero_eq_zero_house_function_and_theta_polynomials y₁
    rw [hshift, map_smul, map_sub, map_smul, h2] at h1
    have hθ : base_scale_factor (sym v) y₁ ≠ 0 := by rw [← h_log_height_bound_2]; exact hy₀
    simp only [smul_eq_mul, zero_sub, mul_neg, neg_eq_zero] at h1
    exact mul_ne_zero hκ (mul_ne_zero hθ ht) h1

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
