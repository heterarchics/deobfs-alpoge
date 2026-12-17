module

public import Proofs.log_series_modular

@[expose] public section

namespace modular_forms_core.E
open valuation_height_bounds_3 hiding cocycle_type good_coefficient_system cocycle_eval triple_product_valuation_height_bounds_5 log_series_term single_log_series weighted_cocycle_sum main_expression_two_var eisenstein_series_factor
  quadratic_exponent_sum main_formula exponent_a exponent_b eisenstein_product_def p_trace_formula modified_coefficient determinant_sum structure_pseudo_modular_data

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : cocycle_type p}
  {F : subgroup_type p → mat2_zmod_p p → ℍ → ℂ} {ψ : subgroup_type p}

theorem good_coefficient_system.sl2_action_invariance_of (H : good_coefficient_system t N₀ m₀ c F) (hψ : ψ.submodule_predicate_via_naturals t)
    (g : SL(2, ℤ)) (τ₂ : ℍ) : ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      eisenstein_series_factor c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ τ₁ (g • τ₂) = eisenstein_series_factor c ψ m₀ τ₁ τ₂ := by
  obtain ⟨h, -, analyticity_hyp, nonvanishing_log_representation⟩ := H.existence_modular_function_properties
  have det_bound_divisibility : (g.1.map ((↑) : ℤ → ZMod p) * ψ).submodule_predicate_via_naturals t := by
    refine hψ.left ?_
    have h1 : (g.1.map ((↑) : ℤ → ZMod p)).det = ((g.1.det : ℤ) : ZMod p) :=
      ((Int.castRingHom (ZMod p)).map_det g.1).symm
    rw [h1, g.2, Int.cast_one]; exact one_ne_zero
  obtain ⟨Y₁, pos_def_preserved⟩ := nonvanishing_log_representation ψ hψ τ₂
  obtain ⟨Y₂, h_map_im_eq⟩ := nonvanishing_log_representation _ det_bound_divisibility (g • τ₂)
  refine ⟨max Y₁ Y₂, fun τ₁ hτ₁ => ?_⟩
  rw [(h_map_im_eq τ₁ (lt_of_le_of_lt (le_max_right _ _) hτ₁)).2,
    (pos_def_preserved τ₁ (lt_of_le_of_lt (le_max_left _ _) hτ₁)).2]
  simp only [analyticity_hyp ψ hψ g]

end modular_forms_core.E
