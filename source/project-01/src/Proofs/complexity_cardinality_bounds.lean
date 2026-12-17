module

public import Proofs.lattice_matching_encoding_2

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section

namespace lattice_matching_encoding
variable {𝓛 : complex_structure_circuit_complexity_encoding} {N q s : ℕ}

def asymptotic_growth_condition (𝓛 : complex_structure_circuit_complexity_encoding) (N : ℕ) : Prop :=
  card 𝓛.source_index_type * (card 𝓛.primrec_family_exists + card 𝓛.quasi_norm_structure) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.poly_roots_set + 𝓛.hermitian_bilinear_form_pure + 1) ≤ N

namespace asymptotic_growth_condition
variable (h : asymptotic_growth_condition 𝓛 N)
include h
lemma curry_at_pair : card (𝓛.source_index_type × 𝓛.quasi_norm_structure) + card (transcendence_setup_transcendence_approximation_main 𝓛) ≤ N := by
  have e : card (transcendence_setup_transcendence_approximation_main 𝓛) = 2 ^ 𝓛.T * 𝓛.poly_roots_set := by simp
  rw [Fintype.card_prod, e]
  simp only [asymptotic_growth_condition, mul_add] at h
  omega
lemma identity_basis : card 𝓛.dimension_parameters + 1 ≤ 2 * N := by
  have e : card 𝓛.dimension_parameters = 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) + 2 * (2 ^ 𝓛.T * 𝓛.poly_roots_set) + 2 ^ 𝓛.T * 𝓛.hermitian_bilinear_form_pure := by simp; ring
  have := Nat.two_pow_pos 𝓛.T
  simp only [asymptotic_growth_condition, mul_add, mul_one] at h
  omega
lemma product_card_le_n : card 𝓛.source_index_type * card 𝓛.primrec_family_exists ≤ N := by simp only [asymptotic_growth_condition, mul_add] at h; omega
lemma power_two_le_n : 2 ^ 𝓛.T ≤ N := by simp only [asymptotic_growth_condition, mul_add] at h; omega

variable {compatible_norm_map_structure : Type} [Fintype compatible_norm_map_structure]
lemma pair_elimination_map (h3 : card compatible_norm_map_structure + 2 * 𝓛.T + 4 ≤ q) :
    card 𝓛.source_index_type * card (𝓛.primrec_family_exists ⊕ 𝓛.quasi_norm_structure × ((Bool ⊕ 𝓛.coproduct_type) ⊕ Option compatible_norm_map_structure ⊕ Unit)) ≤ N * q := by
  have a : card ((Bool ⊕ 𝓛.coproduct_type) ⊕ Option compatible_norm_map_structure ⊕ Unit) ≤ q := by simp; omega
  have b : card 𝓛.source_index_type * (card 𝓛.primrec_family_exists + card 𝓛.quasi_norm_structure) ≤ N := le_of_add_le_left h
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.quasi_norm_structure]
  calc _ ≤ card 𝓛.source_index_type * (card 𝓛.primrec_family_exists * q + card 𝓛.quasi_norm_structure * q) := by
        gcongr; exact Nat.le_mul_of_pos_right _ (by omega)
    _ = card 𝓛.source_index_type * (card 𝓛.primrec_family_exists + card 𝓛.quasi_norm_structure) * q := by ring
    _ ≤ _ := by gcongr
lemma card_option_product_le_nq (h3 : 2 * 𝓛.T + 1 ≤ q) : card ((𝓛.source_index_type × 𝓛.quasi_norm_structure) × Option 𝓛.coproduct_type) ≤ N * q := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (le_of_add_le_left h.curry_at_pair) (by simp; omega)
lemma canonical_chain (h3 : 𝓛.b + 1 ≤ q) : card (𝓛.dimension_parameters × Option (Fin 𝓛.b)) ≤ 2 * (N * q) := by
  rw [Fintype.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul (le_of_add_le_left h.identity_basis) (by simpa)
lemma option_eval_helper (h3 : card compatible_norm_map_structure + 1 ≤ q) : card (Fin (card (transcendence_setup_transcendence_approximation_main 𝓛)) × Option compatible_norm_map_structure) ≤ N * q := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul (le_of_add_le_right h.curry_at_pair) (by simpa)
lemma card_complex_product_le_five_nq (h3 : 𝓛.b + 2 * 𝓛.T + 1 ≤ q) :
    card (bool_vec 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.W_x_T_l) × (𝓛.primrec_family_exists ⊕ 𝓛.quasi_norm_structure × Option 𝓛.coproduct_type) ⊕
      (𝓛.height_pi_product ⊕ Fin 𝓛.poly_roots_set × Bool ⊕ Fin 𝓛.hermitian_bilinear_form_pure) × Option (Fin 𝓛.b))) ≤ 5 * (N * q) := by
  have e : card (bool_vec 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.W_x_T_l) × (𝓛.primrec_family_exists ⊕ 𝓛.quasi_norm_structure × Option 𝓛.coproduct_type) ⊕
      (𝓛.height_pi_product ⊕ Fin 𝓛.poly_roots_set × Bool ⊕ Fin 𝓛.hermitian_bilinear_form_pure) × Option (Fin 𝓛.b))) = card 𝓛.source_index_type * card 𝓛.primrec_family_exists +
      card ((𝓛.source_index_type × 𝓛.quasi_norm_structure) × Option 𝓛.coproduct_type) + card (𝓛.dimension_parameters × Option (Fin 𝓛.b)) + 2 ^ 𝓛.T := by simp; ring
  have := h.product_card_le_n
  have := h.power_two_le_n
  have := h.card_option_product_le_nq (q := q) (by omega)
  have := h.canonical_chain (q := q) (by omega)
  have := Nat.le_mul_of_pos_right N (show 0 < q by omega)
  omega
lemma divisor_total_space (h3 : card compatible_norm_map_structure + 𝓛.b + 2 * 𝓛.T + 100 ≤ q) :
    card ((((𝓛.source_index_type × (𝓛.primrec_family_exists ⊕ 𝓛.quasi_norm_structure × ((Bool ⊕ 𝓛.coproduct_type) ⊕ Option compatible_norm_map_structure ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (transcendence_setup_transcendence_approximation_main 𝓛)) × Option compatible_norm_map_structure) ⊕
      (𝓛.source_index_type × 𝓛.quasi_norm_structure) × Option 𝓛.coproduct_type) ⊕ 𝓛.dimension_parameters × Option (Fin 𝓛.b)) +
    (s + 16 * 2 ^ card Empty + 3 * N * q ^ 4 + 3 * N * q ^ 4 + 3 * N * q ^ 4 +
      card (bool_vec 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.W_x_T_l) × (𝓛.primrec_family_exists ⊕ 𝓛.quasi_norm_structure × Option 𝓛.coproduct_type) ⊕
        (𝓛.height_pi_product ⊕ Fin 𝓛.poly_roots_set × Bool ⊕ Fin 𝓛.hermitian_bilinear_form_pure) × Option (Fin 𝓛.b)))) ≤ s + N * q ^ 100 := by
  have := h.pair_elimination_map (compatible_norm_map_structure := compatible_norm_map_structure) (q := q) (by omega)
  have := h.card_option_product_le_nq (q := q) (by omega)
  have := h.canonical_chain (q := q) (by omega)
  have := h.option_eval_helper (compatible_norm_map_structure := compatible_norm_map_structure) (q := q) (by omega)
  have := h.card_complex_product_le_five_nq (q := q) (by omega)
  have hN : 1 ≤ N := Nat.one_le_two_pow.trans h.power_two_le_n
  have : 17 ≤ N * q := by nlinarith
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have : 11 * (N * q) + 9 * (N * q ^ 4) ≤ N * q ^ 100 := by
    have : N * q ≤ N * q ^ 1 := by simp
    nb
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_empty,
    Fintype.card_prod 𝓛.source_index_type, mul_assoc 3]
  omega
end asymptotic_growth_condition

end lattice_matching_encoding
end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
