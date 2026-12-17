module

public import Proofs.circuit_complexity_encoding_2
public import Proofs.poly_circuit_encoding
import Proofs.bounded_auxiliary_map_composition
import Proofs.valuation_term_bound

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord normed_field_to_absolute_value_eq_norm inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

theorem existence_of_good_packing {𝓛 : complex_structure_circuit_complexity_encoding} {x c : ℕ} (hψ : 𝓛.good_key_property) (hn : 𝓛.bounded_collision_scheme c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (reduction_coordinate_height_dichotomy : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.integral_valuation_lift + 1) + (c + 1) * (card 𝓛.height_pi_product + 1)) * 𝓛.T ^ 5 ≤ x)
    (z_sub_x_ne_zero : x ≤ 2 ^ 𝓛.T) : @uniformly_expressible_family Val.valuation_trivial _ _ _ (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : good_pairing_structure 𝓛 x)
      (y : bool_vec 𝓛.T → Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.integral_valuation_lift ⊕ 𝓛.height_pi_product × Fin 𝓛.b ⊕ Fin 𝓛.option_eval_logheight → F) =>
      ite_one_zero (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.existence_of_encoding_with_bounds fun g k => y g (.inl k)).color_weight_function c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.existence_of_encoding_with_bounds fun g k => y g (.inl k)).def_reindex_slice (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          ite_one_zero ((P.existence_of_encoding_with_bounds fun g k => y g (.inl k)).source_lookup (g, .inr (.inl (r, false))) ≠ none)) :=
  main_existence_theorem_circuit_complexity_encoding_5 hψ hn hb h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero

theorem packing_with_bounded_complexity [V : Val] {𝓛 : complex_structure_circuit_complexity_encoding} {x c s α : ℕ} (hψ : 𝓛.good_key_property) (hn : 𝓛.bounded_collision_scheme c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
    (h5 : 10 ^ 8 ≤ 𝓛.T) (reduction_coordinate_height_dichotomy : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.integral_valuation_lift + 1) + (c + 1) * (card 𝓛.height_pi_product + 1)) * 𝓛.T ^ 5 ≤ x) (z_sub_x_ne_zero : x ≤ 2 ^ 𝓛.T)
    (bounded_monomial_support : Fin (𝓛.H + 1) → (bool_vec 𝓛.T → 𝓛.type_c ⊕ Bool × 𝓛.type_d → F) → nnreal_weighted_index) (hB : ∀ c, expressible_by_small_shifted_circuit_single s α (bounded_monomial_support c)) :
    uniformly_expressible_family (20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
                                  10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.height_pi_product + (𝓛.l + 2) * card 𝓛.triple_coproduct_type))
      (3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * α) fun (P : good_pairing_structure 𝓛 x) (y : bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) =>
      P.submodule_x (fun a => 𝓛.reindex_fn y (a.1, .inr a.2)) (fun c z a b => bounded_monomial_support c (merge_two_families z a b)) (𝓛.sup_icIci_family 0 y) (𝓛.sup_icIci_family 1 y) := by
  have color_weight_function : equiv_valuation_valuation_equivalence_properties.valuation_condition_index_type_construction 𝓛 x (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) :=
    @uniformly_expressible_family.mono Val.valuation_trivial _ _ _ _ _ _ _ _ _ (existence_of_good_packing hψ hn hb h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero) le_rfl le_rfl fun P y =>
      prop_to_field_indicator_iff (and_congr_right' (equiv_valuation_valuation_equivalence_properties.valuation_component_characterization (y := fun g k => y g (.inr k))).symm)
  exact (equiv_valuation_valuation_equivalence_properties.main_bound_composition_index_type_construction color_weight_function hn hb hB).mono (equiv_valuation_valuation_equivalence_properties.support_size_decreases h5 reduction_coordinate_height_dichotomy h7) (equiv_valuation_valuation_equivalence_properties.linear_bound_in_T h5 h7) fun _ _ => rfl

end
end entropy_decomposition_determinant.circuit_complexity_encoding
