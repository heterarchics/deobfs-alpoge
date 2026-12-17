module

public import Proofs.entropy_fiber_decomposition
public import Proofs.norm_entropy_fiber_3
public import Proofs.sharpener_witness
public import Proofs.diagonal_sequence_existence
public import Proofs.norm_entropy_decomposition
public import Proofs.flat_nonempty_structure

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

theorem existence_of_entropy_method_delta (C : minimal_flat_with_liouville_property) (Z : flat_structure_indexed_norm_entropy_fiber C.F) : ∃ Δ, entropy_method_data path_x.chain_of_boxes (integrated_step_function Z.F) Δ := by
  refine existence_of_delta_decomposition _ fun I E P hP => ?_
  refine diagonal_existence I E _ (Z.step_function_additivity I E) (Z.property_holds_indexed_norm_entropy_fiber_3 I E) P hP (prime_indexed_flat_family C Z I E) (fun ℓ hℓ => ?_)
    (prime_family_satisfies_condition C Z P hP)
  have hp := hP ℓ hℓ
  rw [prime_flat_q_extraction C hp Z]
  set Φ := make_flat_instance C hp Z I E
  exact ⟨⟨Φ.q_monotone_under_isomorphism, Φ.q_monotone_under_combination, Φ.q_scaling_invariance_under_column_op hp.ne_zero (flat_val_scalar_decrement C hp), Φ.q_invariant_under_renaming, Φ.q_satisfies_indexed_norm_entropy_fiber_2, Φ.q_is,
    Φ.q_satisfies_indexed_norm_entropy_fiber_3 Z⟩, Φ.q_is_subadditive, Φ.q_doubling_self_join⟩

theorem bounded_presentation_exists_for_flat (C : minimal_flat_with_liouville_property) (Z : flat_structure_indexed_norm_entropy_fiber C.F) : existence_of_special_polynomials :=
  let ⟨Δ, hΔ⟩ := existence_of_entropy_method_delta C Z
  ⟨⟨Z.M, Z.mass, Z.F, Z.move, Z.normal, Z.add, Z.prod, Δ, hΔ⟩⟩

theorem phi_lattice_hom_def (C : minimal_flat_with_liouville_property) : existence_of_special_polynomials :=
  let ⟨Z⟩ := flat_nonempty C.F (C.of_level_set_bound _ C.mem)
  bounded_presentation_exists_for_flat C Z

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
