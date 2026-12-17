import Proofs.theta_series_local_chart
import Proofs.block_matrix_decomposition_2

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Set

theorem tangential_ideal_from_conjugation_and_chart (h4 : complex_conjugation_axioms) (z_sub_x_ne_zero : chart_existence_theta_series_lie_algebra) : tangential_ideal_statement := by
  intro g r 𝔩 T₀ hN
  obtain ⟨D', Φ, Ξ, hC⟩ := z_sub_x_ne_zero g r 𝔩 T₀ hN
  have differentiability_of_matrix_determinant : (lifted_char_poly_eval T₀).det ≠ 0 := (h4 g r T₀ hN.1).1
  have hcol : ∀ a j, lifted_char_poly_eval T₀ a (Sum.inl j) = Matrix.fromRows T₀ 1 a j := fun a j => by
    simp [lifted_char_poly_eval, extract_row_from_torus]
  obtain ⟨𝒬, h1, h2⟩ := block_matrix_decomposition.analytic_family_tangent_space_characterization (lifted_char_poly_eval T₀) differentiability_of_matrix_determinant T₀ hcol hC.op.1 hC.op.2.2.1 Φ Ξ hC.ind hC.analytic hC.op.2.2.2.1
    (fun c hc => by
      obtain ⟨k, from_membership, transfer_prop_a⟩ := hC.rat c hc
      exact ⟨k, from_membership, transfer_prop_a⟩)
    (idempotent_trace_decomposition 𝔩 T₀ : Set (triplet_structure (g + r))) (fun Δ => by
      have k := (hC.tan 0 hC.op.2.2.1).2 Δ
      rw [hC.op.2.2.2.1] at k
      exact k)
  refine ⟨𝒬, fun P hP T hT => h1 P hP T (by rw [hC.op.2.2.2.2]; exact hT), fun Δ hΔ => h2 Δ hΔ⟩

end theta_series_lie_algebra
