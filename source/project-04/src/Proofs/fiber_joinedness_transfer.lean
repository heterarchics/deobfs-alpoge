import Proofs.transcendence_basis_extension
import Proofs.logarithmic_derivative_laws
set_option autoImplicit false

namespace transcendence_bounded_freeness.dual_pair_separation

theorem move : valuation_extension_property_foundations := by
  intro E L σ _ m_theorem _ _ _ _ _ ψ Z D₀ n D y morphism_evaluation_at_points cr hy
  let _ := ψ.toAlgebra
  have := morphism_evaluation_at_points.fin
  have join_span_pair_torus_invariant : IsTranscendenceBasis ℚ Z := morphism_evaluation_at_points.ind.isTranscendenceBasis_iff_isAlgebraic.2
    (IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance)
  obtain ⟨al, e, j, ring_int_embedding, hj⟩ := derivation_dual_basis_valuation.main_extension_construction join_span_pair_torus_invariant morphism_evaluation_at_points.dual cr.tb cr.dual hy
  refine ⟨j, ring_int_embedding, fun O u ⟨hk, u0, ht, hw⟩ => ?_⟩
  have tower_bounded_by_base_polynomial_evaluation_and_height := derivation_dual_basis_valuation.valuation_preserving_shift_gives_basis cr.tb u0 ht hw
  obtain ⟨u', h_transcendence_basis_4, h1, h2, pr⟩ := derivation_dual_basis_valuation.swap_zero_eval join_span_pair_torus_invariant e hk u0 ht hw
  obtain ⟨D', hD'⟩ := (transcendence_basis_property_foundations_2 E σ u' m_theorem.fg h_transcendence_basis_4).1
  refine ⟨derivation_dual_basis_valuation.nonzero_det_implies_nonzero_entries tower_bounded_by_base_polynomial_evaluation_and_height cr.dual, u', e 0, D', hD', ⟨fun c => ?_, h1, h2⟩, (congrArg O.valuation hj).trans_le
    (derivation_dual_basis_valuation.last_active_index tower_bounded_by_base_polynomial_evaluation_and_height hk u0 ht hw (fun N K h c hc => ?_) e h_transcendence_basis_4 hD'.dual pr)⟩
  · have := hk c
    rw [ValuationSubring.mem_comap]
    simpa using this
  · exact Val.quotient_property (D := D) (fun m => by simpa using hk (m : ℚ)⁻¹) (K := K) (fun a => h a a.2) hc

end transcendence_bounded_freeness.dual_pair_separation
