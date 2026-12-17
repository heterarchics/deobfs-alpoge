module
public import Proofs.integral_point_height_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.Integral
open NumberField Height Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data valuation_height_bounds_4.heights_valuations_kahler

private lemma bounded_set_degree_monotone {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    {N N' : ℕ} {T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))} (h : hom_dense_approximation N' T) (hN : N ≤ N') : hom_dense_approximation N T :=
  fun H hH hd => h H hH (hd.trans hN)

private lemma monotone_in_E_integral_point_heights {Z σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    [NumberField F] {z : Z → F} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {E E' : ℝ} (h : height_bound_condition_implicit_height_bound_framework z x v E)
    (hE : E ≤ E') : height_bound_condition_implicit_height_bound_framework z x v E' :=
  fun a b ha hb => (h a b ha hb).trans hE

private lemma log_abs_discriminant_nonneg_integral_point_heights_2 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

private lemma integral_bound_monotone {N N' : ℕ → ℕ} {Q : ℕ → ℕ → Prop} {err err' : ℕ → ℕ → ℝ → ℝ}
    (h : general_height_bound_framework N Q err) (hN : ∀ g, N g ≤ N' g)
    (he : ∀ g (F : Type) [Field F] [NumberField F], Q g (finrank ℚ F) →
      err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) ≤ err' g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) :
    general_height_bound_framework N' Q err' := by
  intro g Z σ ν _ _ _ _ _ ρ hc hρ F _ _ hQ z T hT hD
  obtain ⟨p, hp, hs⟩ := h g Z σ ν ρ hc hρ F hQ z T hT (bounded_set_degree_monotone hD (hN g))
  exact ⟨p, hp, monotone_in_E_integral_point_heights hs (by linarith [he g F hQ])⟩

theorem monotone_property_g {G G' : ℕ → ℕ} (h : unconditional_height_bound_implicit_height_bound_framework G) (hG : ∀ b, G b ≤ G' b) : unconditional_height_bound_implicit_height_bound_framework G' := by
  refine integral_bound_monotone h hG fun g F _ _ _ => ?_
  have hL := log_abs_discriminant_nonneg_integral_point_heights_2 F
  have hc : (G (g + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by exact_mod_cast hG _
  exact mul_le_mul_of_nonneg_right hc (by linarith)

theorem monotone_property_h {G G' : ℕ → ℕ} (h : degree_constrained_height_bound G) (hG : ∀ b, G b ≤ G' b) :
    degree_constrained_height_bound G' := by
  refine integral_bound_monotone h hG fun g F _ _ _ => ?_
  have hc : (G g : ℝ) ≤ G' g := by exact_mod_cast hG g
  linarith

end valuation_height_bounds_4.Integral
