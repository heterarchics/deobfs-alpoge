import Proofs.bilinear_form_valuation
import Proofs.valuation_property_template

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix
section h_section_54
variable {K : Type} [Field K] (v : Val K)
end h_section_54
section section_name_49
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] (v : Val K)
variable {c : ℕ} {b : ℝ}
end section_name_49
section term_qbkkpo
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K] {T : Submodule K (vec_2 n K)} (R : weight_space_structure L T) (v : Val K)
end term_qbkkpo
section section_aux
variable {n n' : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac n'} {K : Type} [Field K] [CharZero K]
end section_aux
section h_apply_property_8
variable {n n' : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (vec_2 n K)}
  (R : weight_space_structure L T) (v : Val K)
end h_apply_property_8
theorem seminormed_structure_implies_valuation_property [fast_growing_bounds_algebraic.T.Sc] : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.growth_bound_def := by
  intro n n'
  refine ⟨2 * n + 2, fun c hc => ⟨6, ?_⟩⟩
  intro L L' K _ _ T T' R R' v b e e' ψ hpd
  obtain ⟨⟨ok, h_out_component⟩, ⟨hps, group_action_jet_smoothness, -⟩, ⟨hbe, h_b_e_scaling, hπ, -, hgd, -⟩⟩ := hpd
  have hsl' := group_action_jet_smoothness
  obtain ⟨hT, -, -⟩ := hsl'
  have h_has_fpower_series := hps
  obtain ⟨P_holds_for_algebra_map, -, -, -, -⟩ := h_has_fpower_series
  have h_smooth_frac := P_holds_for_algebra_map
  obtain ⟨he, -, directed_by_r, -, -⟩ := h_smooth_frac
  obtain ⟨hb, -⟩ := valuation_constants_bound v ok
  have corollary_Q : (0 : ℝ) ≤ b := by linarith
  refine ⟨valuation_bound_via_idempotent_factorization R v h_out_component (by omega) hps group_action_jet_smoothness h_b_e_scaling hgd,
    valuation_bound_via_idempotent_factorization R v ok (by omega) ⟨P_holds_for_algebra_map, P_holds_for_algebra_map, he, rfl, fun a => ?_⟩ group_action_jet_smoothness hbe ?_, ?_⟩
  · exact (directed_by_r _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])).symm
  · intro j y s hs hy
    show OpSubgroupStructure v (b * s) (e *ᵥ (R.π j *ᵥ y))
    rw [← projection_commutes_with_idempotent R he hT j y]
    exact lifting_condition_integrality_embedding_bounded.fin_enum_to_poly_ring (hπ j) hy corollary_Q hs
  · intro a ha hz
    exact valuation_bound_monotone_weight_decomposition_proximity_2 v (valuation_bound_under_projection R v ok hπ ha hz) (by nlinarith [pow_le_pow_right₀ hb (show 2 ≤ 6 by norm_num)])
end almost_complex_lattice_automorphic.weight_decomposition_proximity
