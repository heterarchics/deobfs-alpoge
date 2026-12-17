module

public import Proofs.canonical_energy_state
import Proofs.approximation_minimal_set
import Proofs.index_agreement_congruence

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_data_witness_construction

variable {I : Finset Nat_index_type} {j : ℕ} {g : Equiv.Perm (coordinate_function_space Nat_index_type)}

theorem move_preserves_invariant (x : path_2 Nat_index_type) : common_energy_set_of_element (x.move g) = common_energy_set_of_element x := by
  have h : eventually_constant_on_set (x.move g) = eventually_constant_on_set x := funext fun E => propext (and_congr_right fun _ =>
    forall₅_congr fun _ _ _ _ _ => (nonzero_eval_subtype.move_order_equiv g).injective.eq_iff)
  rw [common_energy_set_of_element, common_energy_set_of_element, h]

private theorem image_card_equivariance {A B : Type} [Fintype A] [DecidableEq B] {f f' : A → B}
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') : #(univ.image f) = #(univ.image f') := by
  have le {f f' : A → B} (h : ∀ a a', f a = f a' → f' a = f' a') : #(univ.image f') ≤ #(univ.image f) := by
    refine card_le_card_of_surjOn (Function.extend f f' id) fun b hb => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 hb
    exact ⟨f a, mem_image_of_mem f (mem_univ a), Function.FactorsThrough.extend_apply (fun _ _ => h _ _) id a⟩
  exact le_antisymm (le fun a a' => (h a a').2) (le fun a a' => (h a a').1)

variable {e : hypothesis_bundle_cocycle_weight_difference I j ≃ hypothesis_bundle_cocycle_weight_difference I j}
  (he : ∀ (Y : tree_node_tree_pullback_submodule Nat_index_type) ω ω', (e ω).approximation_step_frobenius_approximation_convergence (Y.move g) = (e ω').approximation_step_frobenius_approximation_convergence (Y.move g) ↔ ω.approximation_step_frobenius_approximation_convergence Y = ω'.approximation_step_frobenius_approximation_convergence Y)
include he

theorem move_preserves_coefficient (Y : tree_node_tree_pullback_submodule Nat_index_type) : entropy_of_partition (Y.move g) I j = entropy_of_partition Y I j := by
  rw [entropy_of_partition, entropy_of_partition, ← image_card_equivariance (he Y), ← image_univ_equiv e, image_image, image_univ_equiv]
  rfl

theorem move_preserves_indexed_value (x : path_2 Nat_index_type) : scaled_entropy_integral (x.move g) I j = scaled_entropy_integral x I j := by
  simp only [scaled_entropy_integral, path_2.move, move_preserves_coefficient he]

theorem moved_structure_equivalent (x : path_2 Nat_index_type) : ((canonical_energy_state I j (x.move g)).reindex_T e).Eqv (canonical_energy_state I j x) := by
  have hw : ((extended_state_with_energy_construction I j (x.move g) (common_energy_set_of_element x)).reindex_T e).kronecker_delta_index = (extended_state_with_energy_construction I j x (common_energy_set_of_element x)).kronecker_delta_index :=
    congrArg Neg.neg (move_preserves_indexed_value he x)
  rw [canonical_energy_state, canonical_energy_state, move_preserves_invariant]
  refine ⟨delta_kernel_encoding.delta_dominates ((delta_kernel_encoding.has_property_one ..).reindex_T e) (delta_kernel_encoding.has_property_one ..) (fun l => .inr ⟨l, rfl⟩) ?_ hw.le,
    delta_kernel_encoding.delta_dominates (delta_kernel_encoding.has_property_one ..) ((delta_kernel_encoding.has_property_one ..).reindex_T e) (fun l => .inr ⟨l, rfl⟩) ?_ hw.ge⟩
  · rintro (_ | u) ω ω' h
    exacts [congrArg e (h none rfl), (he _ ω ω').2 (h (some u) rfl)]
  · rintro (_ | u) ω ω' h
    exacts [e.injective (h none rfl), (he _ ω ω').1 (h (some u) rfl)]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_data_witness_construction
