module

public import Proofs.circuit_complexity_encoding_2
import Proofs.valuation_evaluation_encoding

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

theorem good_sum_decomposition_circuit_complexity_encoding_2 {𝓛 : complex_structure_circuit_complexity_encoding} {x : ℕ} (P : good_pairing_structure 𝓛 x) (hψ : 𝓛.good_key_property) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (E : (𝓛.sequence_growth_condition → F) → weight_data)
    (w : bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.hermitian_bilinear_form_pure) → galois_setting (𝓛.l + 1)) :
    ∑ κ, is_unit_of_is_unit_submodule (P.good κ) * (P.build_chain_data κ).val E w =
      P.eval_2 (fun a => w (a.1, .inr a.2)) (fun _ z a b => 𝓛.stab_sup_pi (product_of_evaluations_circuit_complexity_encoding E) z * is_unit_of_is_unit_submodule (a = b))
        (fun g p => w (g, .inl p.1) (Fin.cons 0 p.2)) fun g p => w (g, .inl p.1) (Fin.cons 1 p.2) := by
  rw [good_pairing_structure.eval_2, span_single, @sum_elim_decomposition_circuit_complexity_encoding Val.nil_list]
  refine sum_congr rfl fun κ _ => ?_
  by_cases h : P.good κ
  · rw [← elimination_data_witt_vector_valuation_filtration_3.sum_product_equals_val_evaluation_encoding_2 (P.ok κ h) (elimination_data_witt_vector_valuation_filtration_3.construct_injective_cell_structure (P.ok κ h) hψ hb) E κ, indicator_of_true h, one_mul]
    simp only [Sum.elim_inl, indicator_of_true h, one_mul]
  · simp only [Sum.elim_inl, indicator_of_false h, zero_mul, sum_const_zero]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
