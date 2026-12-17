module

public import Proofs.tensor_balance_index
public import Proofs.dyadic_decomposition_conjecture
import Proofs.ghost_box_embedding

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding

def weierstrass_curve_four_element_enumeration : Fin 4 → augmented_label := ![(0, false), (1, false), (0, true), (1, true)]

def four_element_lookup (i : Fin 4) (b : Bool) : augmented_label := weierstrass_curve_four_element_enumeration (circuit_complexity_encoding.cycle_depth_indicator i b)

open box_encoding_distance in
private theorem comparable_pair_exists_for_weierstrass_indices {g : ℕ} (s : transcendence_data_transcendence_height_bounds_2 g) (i : Fin 4) :
    field_lifting_and_implicit_function (list_sign_sum (expand_pair_to_triple s (four_element_lookup i false))) (list_sign_sum (expand_pair_to_triple s (four_element_lookup i true))) ∨
      field_lifting_and_implicit_function (list_sign_sum (expand_pair_to_triple s (four_element_lookup i true))) (list_sign_sum (expand_pair_to_triple s (four_element_lookup i false))) := by
  fin_cases i <;> simp [field_lifting_and_implicit_function, list_sign_sum, expand_pair_to_triple, four_element_lookup, weierstrass_curve_four_element_enumeration, circuit_complexity_encoding.cycle_depth_indicator] <;> omega

theorem metric_embedding_with_routing_bound (κ : ℕ) : ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → euclidean_plane)
    (hm : weighted_family κ → Λ), Function.Injective pos ∧ (∀ i j, dist (pos (hm (i, true, j))) (pos (hm (i, false, j))) = κ) ∧
    (∀ p q, dist (pos p) (pos q) ≤ 4 * κ + 8) ∧
    ∀ h : ℕ, 0 < h → ∀ load : transcendence_data_transcendence_height_bounds_2 (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) → ∃ π : joint_entropy_with_auxiliary (κ * h) → Λ,
      ∑ s, ∑ i, load s i * dist (pos (π (expand_pair_to_triple s (four_element_lookup i false)))) (pos (π (expand_pair_to_triple s (four_element_lookup i true)))) ≤
        √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
      ∀ e, dist (pos (π (contract_triple_to_pair e))) (pos (hm (edge_div_nat_map e))) ≤ 3 := by
  refine ⟨box_encoding_distance.canonical_chain κ, inferInstance, inferInstance, fun p => box_encoding_distance.choose_witness p, fun e => ⟨_, box_encoding_distance.ghost_pair_in_box e⟩,
    box_encoding_distance.integer_pair_to_real_pair_injective.comp Subtype.val_injective, box_encoding_distance.ghost_pair_boolean_flip_distance, fun p q => ?_, fun h hh load hl => ?_⟩
  · linarith [box_encoding_distance.ghost_box_diameter_bound p.2 q.2]
  · obtain ⟨t, ht, h_w_lt_one⟩ := box_encoding_distance.exists_subset_norm_bound hh
      (fun w : transcendence_data_transcendence_height_bounds_2 (κ * h) × Fin 4 => box_encoding_distance.list_sign_sum (expand_pair_to_triple w.1 (four_element_lookup w.2 false)))
      (fun w => box_encoding_distance.list_sign_sum (expand_pair_to_triple w.1 (four_element_lookup w.2 true))) (fun w => comparable_pair_exists_for_weierstrass_indices w.1 w.2)
      (fun w => load w.1 w.2) fun w => hl w.1 w.2
    refine ⟨fun e => ⟨_, box_encoding_distance.box_element_membership ht e⟩, ?_, fun e => ?_⟩
    · simpa only [Fintype.sum_prod_type] using h_w_lt_one
    · linarith [box_encoding_distance.dist_box_vs_direct_le_one ht e]

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant
