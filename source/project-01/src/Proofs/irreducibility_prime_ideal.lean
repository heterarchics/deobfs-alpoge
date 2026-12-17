import Proofs.transcendence_witness
import Proofs.dvr_construction_existence

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.countable_field_embeddings
open MvPolynomial IntermediateField Set
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J (wronskian_2x2 wronskian_valuation_bound_derivation_valuation_bounds_6)

theorem irreducibility_preservation_implies_prime_ideal_consequence (irreducibility_preservation_instance : transcendence_main_conjectures.irreducibility_preservation_and_prime_ideals) (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) : transcendence_main_conjectures.implies_not := by
  intro k K _ _ _ _ fg σ _ _ u D G_composition m f pole gt_implies_trivial_gt
  obtain ⟨η, q, χ, A, B, i, D', top, h_tangent_struct, join_adjoin_refinement, z, q0, field_extension_valuation_closure, rho_image_in_ball, adjusted_quadratic_form, e⟩ := pole
  have id := ((irreducibility_preservation_instance k K σ).2 η h_tangent_struct.tb.1).1 χ z join_adjoin_refinement
  obtain ⟨O, adjugate_times_eval, m1, upper_triangular_forces_zero_column, rho_inv_mul_eq_one, st⟩ := var_selector top (o := none) (i := some i) (Option.some_ne_none i).symm (h_tangent_struct.tb.1.ne_zero i) z
    (fun a p => Ideal.mem_span_singleton.1 (id.le p)) q0 field_extension_valuation_closure adjusted_quadratic_form
  obtain ⟨w, hw, l⟩ := gt_implies_trivial_gt O ⟨adjugate_times_eval, fun c => by simpa using m1 (C c)⟩
  have ch := ((main_result_6_2 k K fg σ u G_composition.tb).2 _ D' h_tangent_struct).2 D G_composition w
  have aeval_ring_hom_transcendence_composite_result : O.valuation (wronskian_2x2 D' w) ≤ 1 := wronskian_valuation_bound_derivation_valuation_bounds_6 w fun τ => Finset.prod_le_one' fun b _ => (O.valuation_le_one_iff _).2 (st _ (fun j p => by
    obtain ⟨j, rfl⟩ := Option.ne_none_iff_exists'.1 p
    rw [show D' (τ b) (η (some j)) = _ from h_tangent_struct.dual (τ b) j]
    split_ifs
    · exact one_mem _
    · exact zero_mem _) _ (hw b))
  have implication_chain_14 : f * wronskian_2x2 D' u ^ m ∈ O := by
    rw [← O.valuation_le_one_iff, map_mul, map_pow]
    rw [one_mul] at l
    refine (mul_le_mul' l le_rfl).trans ?_
    rw [← mul_pow, ← map_mul, mul_comm, ← ch]
    exact pow_le_one' aeval_ring_hom_transcendence_composite_result m
  obtain ⟨index_three, power_bound_formula⟩ := rho_inv_mul_eq_one B rho_image_in_ball
  refine upper_triangular_forces_zero_column ?_
  rw [show (η (some i))⁻¹ = aeval η A * (f * wronskian_2x2 D' u ^ m) * (aeval η B)⁻¹ from inv_eq_of_mul_eq_one_right (by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← e, mul_inv_cancel₀ index_three])]
  exact mul_mem (mul_mem (m1 A) implication_chain_14) power_bound_formula
end transcendence_main_conjectures.countable_field_embeddings
