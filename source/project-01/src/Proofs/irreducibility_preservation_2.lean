import Proofs.transcendence_witness
import Proofs.transcendence_basis_embedding_2
import Proofs.valuation_and_adjoin
set_option autoImplicit false

open MvPolynomial transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J

namespace transcendence_main_conjectures.wronskian_derivation_frames

theorem up (irreducibility_preservation_instance : transcendence_main_conjectures.irreducibility_preservation_and_prime_ideals) (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) : transcendence_main_conjectures.ultrafilter_limit_structure_probabilistic_independence_bounds_2 := by
  rintro k F L _ _ _ _ _ _ _ _ K _ _ j cl ⟨hj, specialized_dimension⟩ σ _ _ u m f ⟨η, q, χ, A, B, i, D, top, G_composition, ir, e1, e2, phi_preserves_sum_condition, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication, nonzero_weight_existence_main_implication_chains_2⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have top' := valuation_adjoin_evaluation.top (F := F) j η top hj
  obtain ⟨D', h_tangent_struct, -⟩ := (main_result_6_2 F L (IntermediateField.fg_def.2 ⟨_, Set.finite_range (j ∘ η), top'⟩) σ (j ∘ η ∘ some)
    (derivation_approximation_framework.dvr_transcendence_basis_embedding.transcendence_basis_from_generic hj specialized_dimension G_composition.tb)).1
  have J : wronskian_2x2 D' (j ∘ u) = j (wronskian_2x2 D u) := by
    rw [wronskian_2x2, wronskian_2x2, AlgHom.map_det]
    exact congrArg Matrix.det (Matrix.ext fun a b => derivation_approximation_framework.dvr_transcendence_basis_embedding.swap_sum_components j G_composition.tb G_composition.dual h_tangent_struct.dual a (u b))
  have ev := valuation_adjoin_evaluation.ev (F := F) j η q
  refine ⟨j ∘ η, algebraMap k F ∘ q, map (algebraMap k F) χ, map (algebraMap k F) A, map (algebraMap k F) B, i, D', top', h_tangent_struct,
    ((irreducibility_preservation_instance k F (Option σ)).1 cl χ).2 ir, by rw [(ev χ).1, e1, map_zero], by rw [(ev χ).2, e2, map_zero], ?_, ?_, ?_, ?_⟩
  · rw [pderiv_map, (ev _).2]
    exact (_root_.map_ne_zero _).2 phi_preserves_sum_condition
  · rw [(ev _).2]
    exact (_root_.map_ne_zero _).2 bounded_rational_projection_from_linear_map
  · rw [Function.comp_apply, bounded_height_and_index_main_implication, map_zero]
  · rw [(ev _).1, (ev _).1, nonzero_weight_existence_main_implication_chains_2, J, map_mul, map_mul, map_mul, map_pow, Function.comp_apply]

end transcendence_main_conjectures.wronskian_derivation_frames
