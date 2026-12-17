module

public import Proofs.tensor_balance_index
public import Proofs.dyadic_decomposition_conjecture
import Proofs.box_encoding_distance

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding

def weierstrass_curve_four_element_enumeration : Fin 4 → augmented_label := ![(0, false), (1, false), (0, true), (1, true)]

def four_element_lookup (i : Fin 4) (b : Bool) : augmented_label := weierstrass_curve_four_element_enumeration (circuit_complexity_encoding.implies_next i b)

open box_encoding_distance in
private theorem pair_ordering_exists {g : ℕ} (s : dense_embedding_data g) (i : Fin 4) :
    matrix_reduction_relation (prod_swap_add_equiv (expand_pair_to_triple s (four_element_lookup i false))) (prod_swap_add_equiv (expand_pair_to_triple s (four_element_lookup i true))) ∨
      matrix_reduction_relation (prod_swap_add_equiv (expand_pair_to_triple s (four_element_lookup i true))) (prod_swap_add_equiv (expand_pair_to_triple s (four_element_lookup i false))) := by
  fin_cases i <;> simp [four_element_lookup, weierstrass_curve_four_element_enumeration, circuit_complexity_encoding.implies_next, expand_pair_to_triple, prod_swap_add_equiv, matrix_reduction_relation] <;> omega

theorem embedding_with_bounded_distortion (κ : ℕ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → grid_pair)
    (hm : weighted_family κ → Λ), Function.Injective pos ∧
    (∀ i j, dist (pos (hm (i, true, j))) (pos (hm (i, false, j))) = κ) ∧
    (∀ p q, dist (pos p) (pos q) ≤ 4 * κ + 8) ∧
    ∀ h : ℕ, 0 < h → ∀ load : dense_embedding_data (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) →
      ∃ π : joint_entropy_with_auxiliary (κ * h) → Λ,
      ∑ s, ∑ i, load s i *
          dist (pos (π (expand_pair_to_triple s (four_element_lookup i false)))) (pos (π (expand_pair_to_triple s (four_element_lookup i true)))) ≤
        √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
      ∀ e, dist (pos (π (contract_triple_to_pair e))) (pos (hm (edge_div_nat_map e))) ≤ 3 := by
  open box_encoding_distance in
  refine ⟨tensor_step_sup κ, inferInstance, inferInstance, (valuation_subring_from_prime_ideal_valuation_galois_descent ·), fun e => ⟨lift_to_extended_index e, encoding_lies_in_box e⟩,
    cyclic_shift_map_is_injective.comp Subtype.val_injective, boolean_flip_distance,
    fun p q => by linarith [box_diameter_bound p.2 q.2], fun h hh load hl => ?_⟩
  obtain ⟨s, hs, hsum⟩ := nonvanishing_shift_exists hh (W := _ × _)
    (fun w => prod_swap_add_equiv (expand_pair_to_triple w.1 (four_element_lookup w.2 false))) (fun w => prod_swap_add_equiv (expand_pair_to_triple w.1 (four_element_lookup w.2 true)))
    (fun w => pair_ordering_exists w.1 w.2) (Function.uncurry load) (fun w => hl w.1 w.2)
  refine ⟨fun e => ⟨box h s (prod_swap_add_equiv e), scaled_box_encoding_in_box hs e⟩, ?_,
    fun e => by linarith [close_encodings_distance_bound hs e]⟩
  simpa only [Fintype.sum_prod_type, Function.uncurry_apply_pair] using hsum

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant
