module
public import Proofs.log_theta_series_coeff

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : mat2_zmod_p p → mat2_zmod_p p → ℍ → ℂ} {ψ : mat2_zmod_p p}

theorem poincare_series_coefficient_conditions.congruence_invariance_under_sl2z (H : poincare_series_coefficient_conditions t N₀ m₀ c F) (hψ : ψ.det = t)
    (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      main_expression_single_var c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ τ₁ (g • τ₂) = main_expression_single_var c ψ m₀ τ₁ τ₂ := by
  obtain ⟨h, -, analyticity_hyp, nonvanishing_log_representation⟩ := H.existence_modular_function_properties
  have det_bound_divisibility : (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = t := by
    rw [Matrix.det_mul, hψ]
    have h1 : (g.1.map ((↑) : ℤ → ZMod p)).det = ((g.1.det : ℤ) : ZMod p) :=
      ((Int.castRingHom (ZMod p)).map_det g.1).symm
    rw [h1, g.2, Int.cast_one, one_mul]
  obtain ⟨Y₁, pos_def_preserved⟩ := nonvanishing_log_representation ψ hψ τ₂
  obtain ⟨Y₂, h_map_im_eq⟩ := nonvanishing_log_representation _ det_bound_divisibility (g • τ₂)
  refine ⟨max Y₁ Y₂, fun τ₁ hτ₁ => ?_⟩
  rw [(h_map_im_eq τ₁ (lt_of_le_of_lt (le_max_right _ _) hτ₁)).2,
    (pos_def_preserved τ₁ (lt_of_le_of_lt (le_max_left _ _) hτ₁)).2]
  simp only [analyticity_hyp ψ hψ g]

end valuation_height_bounds_4
