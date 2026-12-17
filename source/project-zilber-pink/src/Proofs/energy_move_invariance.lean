module

public import Proofs.canonical_energy_state
import Proofs.adherence_kernel_valuation
import Proofs.agreement_on_index_sets

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_data_witness_construction

variable {I : Finset Nat_index_type} {j : ℕ} {g : Equiv.Perm (coordinate_function_space Nat_index_type)}

theorem potential_invariant_under_move (x : path_x Nat_index_type) : commutator_span (x.move g) = commutator_span x := by
  have hi : Function.Injective (tree_node_tree_pullback_submodule.move g) := (nonzero_eval_subtype.move_order_equiv g).injective
  have h : eventually_constant_on_set (x.move g) = eventually_constant_on_set x := funext fun E => by
    simp only [eventually_constant_on_set, path_x.move, hi.eq_iff]
  unfold commutator_span; rw [h]

private theorem image_cardinality_eq_under_equiv {A B : Type} [Fintype A] [DecidableEq B] {f f' : A → B}
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') : #(univ.image f) = #(univ.image f') := by
  have key : ∀ {f f' : A → B}, (∀ a a', f a = f a' ↔ f' a = f' a') →
      #(univ.image f) ≤ #(univ.image f') := fun {f f'} h => by
    refine card_le_card_of_surjOn (Function.extend f' f id) fun b hb => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_coe.1 hb)
    exact ⟨f' a, by simp, Function.FactorsThrough.extend_apply (fun a a' e => (h a a').2 e) id a⟩
  exact (key h).antisymm (key fun a a' => (h a a').symm)

variable {e : evaluation_continuity_factorization I j ≃ evaluation_continuity_factorization I j}
  (he : ∀ (Y : tree_node_tree_pullback_submodule Nat_index_type) ω ω', (e ω).scaled_ker_projection (Y.move g) = (e ω').scaled_ker_projection (Y.move g) ↔ ω.scaled_ker_projection Y = ω'.scaled_ker_projection Y)
include he

theorem coefficient_invariant_under_move (Y : tree_node_tree_pullback_submodule Nat_index_type) : entropy_of_partition (Y.move g) I j = entropy_of_partition Y I j := by
  have h : univ.image (evaluation_continuity_factorization.scaled_ker_projection (Y.move g) ∘ e) = univ.image (evaluation_continuity_factorization.scaled_ker_projection (Y.move g)) := by
    rw [← image_image, image_univ_equiv]
  rw [entropy_of_partition, entropy_of_partition, ← h]
  exact congrArg (fun n : ℕ => Real.log n) (image_cardinality_eq_under_equiv (he Y))

theorem equivariant_under_move (x : path_x Nat_index_type) : ((canonical_energy_state I j (x.move g)).preimage_2 e).Eqv (canonical_energy_state I j x) := by
  have hw : weighted_integral (x.move g) I j = weighted_integral x I j := by simp only [weighted_integral, path_x.move, coefficient_invariant_under_move he]
  have hb := potential_invariant_under_move (g := g) x
  have d₁ := (delta_kernel_encoding.option_rec I j (x.move g) (commutator_span (x.move g))).preimage_2 e
  have d₂ := delta_kernel_encoding.option_rec I j x (commutator_span x)
  refine ⟨delta_kernel_encoding.relation_from_weight_and_data d₁ d₂ (fun l => ?_) (fun l β β' h => ?_) (neg_le_neg hw.ge),
    delta_kernel_encoding.relation_from_weight_and_data d₂ d₁ (fun l => ?_) (fun l β β' h => ?_) (neg_le_neg hw.le)⟩
  all_goals rcases l with _ | u
  exacts [.inl rfl, .inr ⟨some ⟨u, hb ▸ u.2⟩, rfl⟩, congrArg e (h none rfl),
    (he (x u) β β').2 (h (some ⟨u, hb ▸ u.2⟩) rfl), .inl rfl, .inr ⟨some ⟨u, hb.symm ▸ u.2⟩, rfl⟩,
    e.injective (h none rfl), (he (x u) β β').1 (h (some ⟨u, hb.symm ▸ u.2⟩) rfl)]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_data_witness_construction
