module
public import Proofs.circuit_complexity_encoding_3
public import Proofs.circuit_complexity_encoding_10
import Proofs.recursive_solution_decidability
import Proofs.valuation_term_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

theorem main_counting_bound_circuit_complexity_encoding [V : Val] {𝓛 : complex_structure_circuit_complexity_encoding} {x c s α : ℕ} (hψ : 𝓛.main_inductive_structure_p_adic_valuation_galois_2) (hn : 𝓛.bounded_collision_scheme c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
    (h5 : 10 ^ 8 ≤ 𝓛.T) (reduction_coordinate_height_dichotomy : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.centralizing_element + 1) + (c + 1) * (card 𝓛.height_pi_product + 1)) * 𝓛.T ^ 5 ≤ x) (z_sub_x_ne_zero : x ≤ 2 ^ 𝓛.T)
    (bounded_strip_region : Fin (𝓛.H + 1) → (bool_vec 𝓛.T → 𝓛.transfer_structure_embedding_tower_proportionality ⊕ Bool × 𝓛.idempotent_projection_properties → F) → p_adic_condition) (hB : ∀ c, expressible_by_small_shifted_circuit_single s α (bounded_strip_region c)) :
    uniformly_expressible_family (20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
                                  10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.height_pi_product + (𝓛.l + 2) * card 𝓛.triple_coproduct_type))
      (3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * α) fun (P : good_pairing_structure 𝓛 x) (y : bool_vec 𝓛.T → 𝓛.transcendental_witness → F) =>
      P.four_point_cayley_matrix (fun a => 𝓛.reindex_fn y (a.1, .inr a.2)) (fun c z a b => bounded_strip_region c (min_add_x z a b)) (𝓛.unit_factor_two 0 y) (𝓛.unit_factor_two 1 y) := by
  have hc : same_charpoly_under_rep.valuation_condition_index_type_construction 𝓛 x (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) :=
    uniformly_expressible_family.mono (V := Val.multiplicative_map_preserves_nilpotent) (main_existence_theorem_circuit_complexity_encoding_9 hψ hn hb h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero) le_rfl le_rfl fun _ _ => by
      simp only [same_charpoly_under_rep.valuation_component_characterization]
  exact (same_charpoly_under_rep.main_bound_composition_index_type_construction hc hn hb hB).mono (same_charpoly_under_rep.combined_card_bound h5 reduction_coordinate_height_dichotomy h7)
    (same_charpoly_under_rep.linear_bound_in_T (A := 𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.centralizing_element + 1)) h5 h7) fun _ _ => rfl

end
end entropy_decomposition_determinant.circuit_complexity_encoding
