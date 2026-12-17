import Proofs.symplectic_block_matrix_3
import Proofs.analytic_matrix_operations

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Set

theorem analytic_range_containment_theorem (h4 : complex_conjugation_axioms) (z_sub_x_ne_zero : chart_existence_theta_series_lie_algebra) (h_sub_ne_zero : orbit_topology_axioms) : analytic_range_containment := by
  intro g r κ _ D β 𝒳 hD hdc_2 hβ hc hX bilinear_sum_eq germ_eq_f
  obtain ⟨w, hw, hg⟩ := germ_eq_f
  have hm : ∀ u ∈ D, β u ∈ extended_siegel_domain g r := fun u hu => bilinear_sum_eq ⟨u, hu, rfl⟩
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : ∀ X ∈ 𝒳, ∀ y ∈ extended_siegel_domain g r, y ∈ closure X → y ∈ X := by
    intro X hXm y hy hyc
    obtain ⟨𝔩, T, hN, rfl⟩ := hX X hXm
    exact (h_sub_ne_zero g r 𝔩 T hN).2.2.1 y hy hyc
  have h_continuous_at : ∀ x ∈ D, ContinuousAt β x := fun x hx =>
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hβ i j x hx).continuousAt
  have h_beta_bound_3 : ContinuousOn β D := fun x hx => (h_continuous_at x hx).continuousWithinAt
  obtain ⟨X, hXm, V, hVo, hVn, h_third_3, poly_inequality⟩ := analytic_matrix_operations.local_covering_by_countable_family hD h_beta_bound_3 hm hc nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation hw hg
  refine ⟨X, hXm, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨𝔩, T, hN, rfl⟩ := hX X hXm
  refine analytic_matrix_operations.preconnected_propagation_analytic_matrix_operations hD hdc_2.isPreconnected hVo hVn h_third_3 poly_inequality ?_ u hu
  intro w' hw' hacc
  have hbw : β w' ∈ shifted_set 𝔩 T := by
    refine nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation _ hXm (β w') (hm w' hw') ?_
    have k := mem_closure_image (h_continuous_at w' hw') hacc
    refine closure_mono ?_ k
    rintro _ ⟨u', hu', rfl⟩
    exact hu'.self_of_nhds
  obtain ⟨-, h_second_comp, -⟩ := h_sub_ne_zero g r 𝔩 T hN
  obtain ⟨hN', hws, -⟩ := h_second_comp (β w') hbw
  obtain ⟨D', Φ, Ξ, hC⟩ := z_sub_x_ne_zero g r 𝔩 (β w') hN'
  have h_zero_locus_prop : shifted_set 𝔩 T = Φ '' D' := by rw [← hws, hC.op.2.2.2.2]
  rw [h_zero_locus_prop] at hacc ⊢
  have differentiability_of_matrix_determinant : (lifted_char_poly_eval (β w')).det ≠ 0 := (h4 g r (β w') (hm w' hw')).1
  exact analytic_matrix_operations.analytic_continuation_via_matrix_factorization hD hβ (lifted_char_poly_eval (β w')) differentiability_of_matrix_determinant hC.op.1 hC.op.2.2.1 Φ Ξ hC.ind
    (fun c hc => by
      obtain ⟨k, from_membership, transfer_prop_a⟩ := hC.rat c hc
      exact ⟨k, from_membership, transfer_prop_a⟩) hw' hC.op.2.2.2.1 hacc

end theta_series_lie_algebra
