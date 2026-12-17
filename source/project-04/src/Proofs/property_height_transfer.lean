import Proofs.bounded_degree_implications
import Proofs.covering_transfer_bounds
import Proofs.adjoin_algebraic_transcendence
set_option autoImplicit false
namespace transcendence_main_conjectures.delta_integrality_discriminant.Y
open transcendence_main_conjectures.W
theorem y_property_transfer (block_to_move_alt : transcendence_main_conjectures.Y.prop_covering_without_solutions) (decomposition_and_linear_preservation_from_effective_bounds : transcendence_main_conjectures.Y.prop_decomposition_and_linear_preservation) (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) : transcendence_main_conjectures.Y.conjunction_of_three_conditions_bounded_degree_implications := fun va wp => by
  obtain ⟨C, c, hC⟩ := block_to_move_alt va wp
  obtain ⟨D, d, hD⟩ := decomposition_and_linear_preservation_from_effective_bounds
  have key : transcendence_main_conjectures.number_field_height.uniform_degree_bound_scheme fun B K X => ∃ a b, a * b + a + b ≤ B ∧ type_c a b (derivation_approximation_framework.span_relation_weighted_sum_generators.morphism_group K X) X := fun k _ _ _ σ N l t i K r X x => by
    have m := Nat.mul_le_mul_right σ l
    have s : bounded_by_m 21 2 σ (σ * σ + σ) := .add (.mul .le_of_le_R .le_of_le_R) .le_of_le_R
    have a := bounded_by_m.ack_le_add_iter (c _) s
    have b := bounded_by_m.ack_le_add_iter (d _) (bounded_by_m.add a s.mono)
    exact ⟨_, _, (bounded_by_m.add (j := 1000200) (.add (.mul a.mono b.mono) a.mono) b.mono).trans (last_active_index (by omega) (by omega)), push (fun _ _ _ _ _ _ j g => derivation_approximation_framework.transcendence_basis_module_bounds.transfer_to_adjoin sub j g) K r x
      (fun Y y => hC _ k _ (by omega) t i Y (monotone_covering_transfer_prime_ideals y (by omega))) fun Z z f => (hD _ k _ (by omega) Z (monotone_covering_transfer_prime_ideals z (by omega))).2 N (by omega) f⟩
  refine ⟨fun k _ _ _ σ N l t i K r X x g => ?_, fun k _ _ _ σ N l t i K r X x => ?_, fun k _ _ _ σ N l t i K r X x g => ?_⟩ <;> obtain ⟨a, b, e, h⟩ := key k σ N l t i K r X x
  · exact (exists_frame_bound h g).imp fun _ p => ⟨p.1.trans (le_trans (by omega) e), p.2⟩
  · exact h.imp fun _ p => ⟨p.1.trans (Nat.cast_le.2 (le_trans (by omega) e)), p.2.1, fun Z z => ⟨(p.2.2 Z z).1, monotone_covering_transfer_prime_ideals (p.2.2 Z z).2.1 (le_trans (by omega) e), (p.2.2 Z z).2.2⟩⟩
  · exact (fiber_card h g).trans (Nat.cast_le.2 (le_trans (by omega) e))
end transcendence_main_conjectures.delta_integrality_discriminant.Y
