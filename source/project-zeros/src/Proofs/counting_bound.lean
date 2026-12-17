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
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

theorem main_counting_bound_circuit_complexity_encoding [V : Val] {𝓛 : complex_structure_circuit_complexity_encoding} {x c s α : ℕ} (hψ : 𝓛.good_key_property) (hn : 𝓛.bounded_collision_scheme c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
    (h5 : 10 ^ 8 ≤ 𝓛.T) (reduction_coordinate_height_dichotomy : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.integral_valuation_lift + 1) + (c + 1) * (card 𝓛.height_pi_product + 1)) * 𝓛.T ^ 5 ≤ x) (z_sub_x_ne_zero : x ≤ 2 ^ 𝓛.T)
    (polarization_compatibility_structure : Fin (𝓛.H + 1) → (bool_vec 𝓛.T → 𝓛.type_c ⊕ Bool × 𝓛.type_d → F) → valuation_and_derivative_properties) (hB : ∀ c, expressible_by_small_shifted_circuit_single s α (polarization_compatibility_structure c)) :
    uniformly_expressible_family (20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
                                  10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.height_pi_product + (𝓛.l + 2) * card 𝓛.triple_coproduct_type))
      (3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * α) fun (P : good_pairing_structure 𝓛 x) (y : bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) =>
      P.submodule_x (fun a => 𝓛.reindex_fn y (a.1, .inr a.2)) (fun c z a b => polarization_compatibility_structure c (min_add_x z a b)) (𝓛.sup_icIci_family 0 y) (𝓛.sup_icIci_family 1 y) := by
  have hc : approx_convergence.valuation_condition_index_type_construction 𝓛 x (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) :=
    uniformly_expressible_family.mono (V := Val.sub_base_case) (main_existence_theorem_circuit_complexity_encoding_9 hψ hn hb h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero) le_rfl le_rfl fun _ _ => by
      simp only [approx_convergence.valuation_component_characterization]
  exact (approx_convergence.main_bound_composition_index_type_construction hc hn hb hB).mono (approx_convergence.combined_card_bound h5 reduction_coordinate_height_dichotomy h7)
    (approx_convergence.linear_bound_in_T (A := 𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.integral_valuation_lift + 1)) h5 h7) fun _ _ => rfl

end
end entropy_decomposition_determinant.circuit_complexity_encoding
