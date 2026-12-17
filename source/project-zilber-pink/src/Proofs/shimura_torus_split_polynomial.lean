import Proofs.symplectic_block_matrix_3
import Proofs.unitary_embedding
import Proofs.analytic_matrix_frechet_derivatives
set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.saturation_subalgebra
open Matrix Complex matrix_quadratic_form_bounds
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem upper_triangle_pairs_split_polynomial_eq_mixed_shimura : algebraic_structure_data_centralizer_adjoin_approximation (unitary_embedding g r) = extended_siegel_domain g r := Set.ext fun T => and_congr_right' (by rw [unitary_embedding_congruence])
theorem full_matrix_from_cols (T : triplet_structure (g + r)) : lifted_char_poly_eval T = apply_group_element_at_index (unitary_embedding g r * (unitary_embedding g r)ᵀ) T :=
  eq_integer_lift T _ (fun _ i => by simp) fun _ j => by simp [low]
theorem equivalence_of_members (𝔨 : Lie (g + r)) (T : triplet_structure (g + r)) : {T' ∈ algebraic_structure_data_centralizer_adjoin_approximation (unitary_embedding g r) | -I • to_onnf_abbrev T' - -I • to_onnf_abbrev T ∈ closure_transfer_across_spans 𝔨} = theta_series_lie_algebra.shifted_set 𝔨 T := by
  rw [upper_triangle_pairs_split_polynomial_eq_mixed_shimura]
  exact Set.ext fun T' => and_congr_right' (by rw [← smul_sub, Submodule.smul_mem_iff _ (neg_ne_zero.2 I_ne_zero)]; rfl)

theorem opaque_chart_existence_from_hypotheses (choice_H_plus_one_le_2_b : block_matrix_decomposition_2) (galois_division_valuation : complex_conjugation_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) : chart_existence_theta_series_lie_algebra := by
  intro g r 𝔩 T h
  have e : ∀ (𝔨 : Lie (g + r)) T, idempotent_trace_decomposition 𝔨 T = (closure_transfer_across_spans 𝔨).map (ev T) := span_image_eq_map_eval
  have m : ∀ 𝔨 : Lie (g + r), theta_series_lie_algebra.product_height 𝔨 T = Module.finrank ℂ ((closure_transfer_across_spans 𝔨).map (ev T)) := fun 𝔨 =>
    congrArg (fun U : Submodule ℂ (triplet_structure (g + r)) => Module.finrank ℂ U) (span_image_eq_map_eval 𝔨 T)
  obtain ⟨D, Φ, Ξ, a, b, c, d, f, s⟩ := p_adic_lift_bound choice_H_plus_one_le_2_b unitary_embedding_isometry map_star_ring_end_eq_self good_uniformization_hypotheses.subfield_containment_holds good_uniformization_hypotheses.matrix_inverse_and_det_derivative_formula_holds (H := fun T => -I • to_onnf_abbrev T)
    (fun T t => by
      have := (galois_division_valuation g r T (upper_triangle_pairs_split_polynomial_eq_mixed_shimura.le t)).1
      rw [← full_matrix_from_cols]
      exact ⟨this.isUnit, full_rank_square_matrix_invertible this⟩) (upper_triangle_pairs_split_polynomial_eq_mixed_shimura.ge h.1) (h_mu_property h.2.2) (symmetry_preserved_under_map (fun A a => (h.2.1 A a).1) h.1.1) (m 𝔩)
  rw [equivalence_of_members] at a
  rw [← full_matrix_from_cols] at d
  refine ⟨D, Φ, Ξ, a, b, c, d, by simpa only [e] using f, fun 𝔨 k => (s _ (h_mu_property k.2.2)).imp fun U u => ?_⟩
  have i := (transfer_integral_closure g r).1 {𝔩, 𝔨}
  rw [sInf_pair, iInf_pair] at i
  rw [m (𝔩 ⊓ 𝔨), e 𝔨, ← equivalence_of_members 𝔨, show closure_transfer_across_spans (𝔩 ⊓ 𝔨) = closure_transfer_across_spans 𝔩 ⊓ closure_transfer_across_spans 𝔨 from i]
  exact u

end theta_series_lie_algebra.saturation_subalgebra
