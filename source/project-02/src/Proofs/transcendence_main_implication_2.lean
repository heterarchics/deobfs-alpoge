import Proofs.vanishing_polynomial_pair
import Proofs.derivation_truncated_shift
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
open MvPolynomial reduced_basis_valuation valuation_ring_transcendence

theorem prop_implies_instance_transcendence_main_implications : theorem_yielding_interpolation_condition := by
  intro hC h_divides hP K _ _ _ u v D hu frame_derivative_formula
  refine ⟨⟨fun ⟨P, h1, h2⟩ y hy => aeval_zero_implies_constant_coeff_zero hC P h1 h2 D y hy,
    fun H => existence_of_vanishing_polynomial_pair hC h_divides hP u v D hu frame_derivative_formula H⟩, ?_⟩
  intro Φ ψ hx
  have h_dual_deriv_3 : Φ.D u = 1 := hx ▸ Φ.hD
  have fwd : ∀ y, aeval ![u, v] (q_cross_term D y) = 0 →
      aeval ![u, v] (q_cross_term D fun m => if m.1 < D then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
        aeval ![u, v] (q_cross_term D fun m => if m.2 < D then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * Φ.D v = 0 := by
    intro y hy
    have := chain_property Φ.D ![u, v] (q_cross_term D y)
    rw [hy, map_zero] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h_dual_deriv_3, mul_one] at this
    rw [truncated_shift_equals_formal_pderiv_x0, truncated_shift_equals_formal_pderiv_x1]
    exact this.symm
  constructor
  · rintro rfl; exact fwd
  · intro H
    have hu' : ∀ c : ℂ, u ≠ algebraMap ℂ K c := fun c h => by
      rw [h, Derivation.map_algebraMap] at h_dual_deriv_3; exact zero_ne_one h_dual_deriv_3
    obtain ⟨G, hG, existence_of_differentiable_determinant_function, moller_column_decomposition, moller_character_formula⟩ := exists_irreducible_vanishing_polynomial hC h_divides hP u v (Or.inl hu')
    let residual_vector := fun m : ℕ × ℕ => G.coeff (Finsupp.equivFunOnFinite.symm ![m.1, m.2])
    have he : q_cross_term D residual_vector = G := hP.surjective_cover G D (fun j => by
      fin_cases j
      · exact moller_character_formula.trans frame_derivative_formula.le
      · exact moller_column_decomposition.trans hu.le)
    have h0 : aeval ![u, v] (q_cross_term D residual_vector) = 0 := by rw [he]; exact (existence_of_differentiable_determinant_function G).2 dvd_rfl
    have h1 := H residual_vector h0
    have h2 := fwd residual_vector h0
    rw [truncated_shift_equals_formal_pderiv_x1, he] at h1 h2
    have kernel_nonzero := pderiv_nonvanishing_at_transcendental_point u v (not_in_image_implies_transcendental_valuation_ring_transcendence hu') hG existence_of_differentiable_determinant_function
    apply mul_left_cancel₀ kernel_nonzero
    linear_combination h1 - h2

end bounded_height_framework.algebraic_independence_bounding
