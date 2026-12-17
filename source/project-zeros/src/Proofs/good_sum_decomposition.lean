module

public import Proofs.circuit_complexity_encoding_3
import Proofs.retraction_indicator_decomposition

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

theorem good_sum_decomposition_circuit_complexity_encoding_3 {𝓛 : complex_structure_circuit_complexity_encoding} {x : ℕ} (P : good_pairing_structure 𝓛 x) (hψ : 𝓛.good_key_property) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
    (E : (𝓛.index_type_third_coproduct → F) → valuation_and_derivative_properties)
    (w : bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.rescale_modulus) → polynomial_function (𝓛.l + 1)) :
    ∑ κ, of_submodule (P.good κ) * (P.existence_of_bound_constants κ).val E w =
      P.submodule_x (fun a => w (a.1, .inr a.2)) (fun _ z a b => 𝓛.div_nat_map (product_of_evaluations_circuit_complexity_encoding E) z * of_submodule (a = b))
        (fun g p => w (g, .inl p.1) (Fin.cons 0 p.2))
        fun g p => w (g, .inl p.1) (Fin.cons 1 p.2) := by
  unfold good_pairing_structure.submodule_x span_single
  rw [@sum_decompose_sum_type_circuit_complexity_encoding_3 Val.sub_base_case]
  refine sum_congr rfl fun κ _ => ?_
  by_cases h : P.good κ
  · rw [positive_eq_one h, one_mul, ← (P.existence_of_bound_constants κ).sum_product_equals_val_evaluation_encoding_3 (P.ok κ h) (pairing_data_structure.index_shift_operator (P.ok κ h) hψ hb) E κ]
    simp only [Sum.elim_inl, positive_eq_one h, one_mul, mul_assoc]
  · simp [h]

end
end entropy_decomposition_determinant.circuit_complexity_encoding
