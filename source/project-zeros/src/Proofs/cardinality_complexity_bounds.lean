module
public import Proofs.lattice_encoding_matching

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section

namespace lattice_matching_encoding
variable {𝓛 : complex_structure_circuit_complexity_encoding} {N q s : ℕ}

def integer_matrix_height_bounds (𝓛 : complex_structure_circuit_complexity_encoding) (N : ℕ) : Prop :=
  card 𝓛.source_index_type * (card 𝓛.AuxiliaryDataStructure + card 𝓛.subexponential_growth) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.option_eval_logheight + 𝓛.rescale_modulus + 1) ≤ N

private lemma tuple_x (n : ℕ) : card (bool_vec n) = 2 ^ n := by
  simp [bool_vec]

namespace integer_matrix_height_bounds
variable (h : integer_matrix_height_bounds 𝓛 N)
include h
lemma curry_at_pair : card (𝓛.source_index_type × 𝓛.subexponential_growth) + card (nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 𝓛) ≤ N := by
  simp only [integer_matrix_height_bounds, nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3, complex_structure_circuit_complexity_encoding.source_index_type, Fintype.card_prod, Fintype.card_fin, tuple_x, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma identity_basis : card 𝓛.is_norm_on_R2 + 1 ≤ 2 * N := by
  simp only [integer_matrix_height_bounds, complex_structure_circuit_complexity_encoding.source_index_type, complex_structure_circuit_complexity_encoding.is_norm_on_R2, complex_structure_circuit_complexity_encoding.height_pi_product, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, tuple_x] at h ⊢
  ring_nf at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma product_cardinality_le_N : card 𝓛.source_index_type * card 𝓛.AuxiliaryDataStructure ≤ N := by
  simp only [integer_matrix_height_bounds, complex_structure_circuit_complexity_encoding.source_index_type, Fintype.card_prod, Fintype.card_fin, tuple_x, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma nsmul_2 : 2 ^ 𝓛.T ≤ N := by
  simp only [integer_matrix_height_bounds, complex_structure_circuit_complexity_encoding.source_index_type, Fintype.card_prod, Fintype.card_fin, tuple_x, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega

variable {diagram_energy_bounds : Type} [Fintype diagram_energy_bounds]
lemma conditional_field_construction (h3 : card diagram_energy_bounds + 2 * 𝓛.T + 4 ≤ q) :
    card 𝓛.source_index_type * card (𝓛.AuxiliaryDataStructure ⊕ 𝓛.subexponential_growth × ((Bool ⊕ 𝓛.coproduct_type) ⊕ Option diagram_energy_bounds ⊕ Unit)) ≤ N * q := by
  have hx : card (𝓛.AuxiliaryDataStructure ⊕ 𝓛.subexponential_growth × ((Bool ⊕ 𝓛.coproduct_type) ⊕ Option diagram_energy_bounds ⊕ Unit)) ≤ (card 𝓛.AuxiliaryDataStructure + card 𝓛.subexponential_growth) * q := by
    simp only [complex_structure_circuit_complexity_encoding.coproduct_type, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_option, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul_left (card 𝓛.subexponential_growth) h3]
  have : card 𝓛.source_index_type * (card 𝓛.AuxiliaryDataStructure + card 𝓛.subexponential_growth) ≤ N := le_trans (Nat.le_add_right _ _) h
  calc _ ≤ card 𝓛.source_index_type * ((card 𝓛.AuxiliaryDataStructure + card 𝓛.subexponential_growth) * q) := Nat.mul_le_mul_left _ hx
    _ ≤ N * q := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ this
lemma card_bound_type_b (h3 : 2 * 𝓛.T + 1 ≤ q) : card ((𝓛.source_index_type × 𝓛.subexponential_growth) × Option 𝓛.coproduct_type) ≤ N * q := by
  rw [Fintype.card_prod (𝓛.source_index_type × 𝓛.subexponential_growth) (Option 𝓛.coproduct_type), Fintype.card_option]
  have := curry_at_pair h
  calc card (𝓛.source_index_type × 𝓛.subexponential_growth) * (card 𝓛.coproduct_type + 1) ≤ card (𝓛.source_index_type × 𝓛.subexponential_growth) * q :=
        Nat.mul_le_mul_left _ (by simp only [complex_structure_circuit_complexity_encoding.coproduct_type, Fintype.card_sum, Fintype.card_fin]; omega)
    _ ≤ N * q := Nat.mul_le_mul_right _ (by omega)
lemma index_block (h3 : 𝓛.b + 1 ≤ q) : card (𝓛.is_norm_on_R2 × Option (Fin 𝓛.b)) ≤ 2 * (N * q) := by
  rw [Fintype.card_prod 𝓛.is_norm_on_R2 (Option (Fin 𝓛.b)), Fintype.card_option, Fintype.card_fin]
  have := identity_basis h
  calc card 𝓛.is_norm_on_R2 * (𝓛.b + 1) ≤ card 𝓛.is_norm_on_R2 * q := Nat.mul_le_mul_left _ h3
    _ ≤ (2 * N) * q := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * (N * q) := by ring
lemma card_bound_option (h3 : card diagram_energy_bounds + 1 ≤ q) : card (Fin (card (nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 𝓛)) × Option diagram_energy_bounds) ≤ N * q := by
  rw [Fintype.card_prod (Fin (card (nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 𝓛))) (Option diagram_energy_bounds), Fintype.card_option, Fintype.card_fin]
  have := curry_at_pair h
  calc card (nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 𝓛) * (card diagram_energy_bounds + 1) ≤ card (nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 𝓛) * q := Nat.mul_le_mul_left _ h3
    _ ≤ N * q := Nat.mul_le_mul_right _ (by omega)
lemma card_bound_large_sum (h3 : 𝓛.b + 2 * 𝓛.T + 1 ≤ q) :
    card (bool_vec 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.W_x_T_l) × (𝓛.AuxiliaryDataStructure ⊕ 𝓛.subexponential_growth × Option 𝓛.coproduct_type) ⊕
      (𝓛.height_pi_product ⊕ Fin 𝓛.option_eval_logheight × Bool ⊕ Fin 𝓛.rescale_modulus) × Option (Fin 𝓛.b))) ≤ 5 * (N * q) := by
  have e : card (bool_vec 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.W_x_T_l) × (𝓛.AuxiliaryDataStructure ⊕ 𝓛.subexponential_growth × Option 𝓛.coproduct_type) ⊕
      (𝓛.height_pi_product ⊕ Fin 𝓛.option_eval_logheight × Bool ⊕ Fin 𝓛.rescale_modulus) × Option (Fin 𝓛.b))) = card 𝓛.source_index_type * card 𝓛.AuxiliaryDataStructure + card ((𝓛.source_index_type × 𝓛.subexponential_growth) × Option 𝓛.coproduct_type) +
      card (𝓛.is_norm_on_R2 × Option (Fin 𝓛.b)) + 2 ^ 𝓛.T := by
    simp only [complex_structure_circuit_complexity_encoding.source_index_type, complex_structure_circuit_complexity_encoding.is_norm_on_R2, complex_structure_circuit_complexity_encoding.height_pi_product, complex_structure_circuit_complexity_encoding.coproduct_type, Fintype.card_prod, Fintype.card_sum, Fintype.card_option,
      Fintype.card_fin, Fintype.card_bool, tuple_x]
    ring
  have := product_cardinality_le_N h
  have := card_bound_type_b h (q := q) (by omega)
  have := index_block h (q := q) (by omega)
  have := nsmul_2 h
  have : N ≤ N * q := Nat.le_mul_of_pos_right _ (by omega)
  omega
lemma total_index_sum (h3 : card diagram_energy_bounds + 𝓛.b + 2 * 𝓛.T + 100 ≤ q) :
    card ((((𝓛.source_index_type × (𝓛.AuxiliaryDataStructure ⊕ 𝓛.subexponential_growth × ((Bool ⊕ 𝓛.coproduct_type) ⊕ Option diagram_energy_bounds ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 𝓛)) × Option diagram_energy_bounds) ⊕
      (𝓛.source_index_type × 𝓛.subexponential_growth) × Option 𝓛.coproduct_type) ⊕ 𝓛.is_norm_on_R2 × Option (Fin 𝓛.b)) +
    (s + 16 * 2 ^ card Empty + 3 * N * q ^ 4 + 3 * N * q ^ 4 + 3 * N * q ^ 4 +
      card (bool_vec 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.W_x_T_l) × (𝓛.AuxiliaryDataStructure ⊕ 𝓛.subexponential_growth × Option 𝓛.coproduct_type) ⊕
        (𝓛.height_pi_product ⊕ Fin 𝓛.option_eval_logheight × Bool ⊕ Fin 𝓛.rescale_modulus) × Option (Fin 𝓛.b)))) ≤ s + N * q ^ 100 := by
  have e : card ((((𝓛.source_index_type × (𝓛.AuxiliaryDataStructure ⊕ 𝓛.subexponential_growth × ((Bool ⊕ 𝓛.coproduct_type) ⊕ Option diagram_energy_bounds ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 𝓛)) × Option diagram_energy_bounds) ⊕
      (𝓛.source_index_type × 𝓛.subexponential_growth) × Option 𝓛.coproduct_type) ⊕ 𝓛.is_norm_on_R2 × Option (Fin 𝓛.b)) = card 𝓛.source_index_type * card (𝓛.AuxiliaryDataStructure ⊕ 𝓛.subexponential_growth × ((Bool ⊕ 𝓛.coproduct_type) ⊕ Option diagram_energy_bounds ⊕ Unit)) + 1 +
      card (Fin (card (nonneg_pairing_def_lipschitz_homomorphism_fiber_function_3 𝓛)) × Option diagram_energy_bounds) + card ((𝓛.source_index_type × 𝓛.subexponential_growth) × Option 𝓛.coproduct_type) +
      card (𝓛.is_norm_on_R2 × Option (Fin 𝓛.b)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit]
  have bounded_rational_projection_from_linear_map : 3 * N * q ^ 4 = 3 * (N * q ^ 4) := by ring
  rw [e, bounded_rational_projection_from_linear_map, Fintype.card_empty, pow_zero]
  have := conditional_field_construction h (q := q) (diagram_energy_bounds := diagram_energy_bounds) (by omega)
  have := card_bound_option h (q := q) (diagram_energy_bounds := diagram_energy_bounds) (by omega)
  have := card_bound_type_b h (q := q) (by omega)
  have := index_block h (q := q) (by omega)
  have := card_bound_large_sum h (q := q) (by omega)
  have hq : 2 ≤ q := by omega
  have ceiling_quotient_formula : N * q ≤ N * q ^ 4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) q)
  have degree_formula_local_embedding_approximation : 20 * (N * q ^ 4) ≤ N * q ^ 100 :=
    calc 20 * (N * q ^ 4) = N * (20 * q ^ 4) := by ring
      _ ≤ N * (q ^ 96 * q ^ 4) := by gcongr; exact le_trans (by norm_num) (Nat.pow_le_pow_left hq 96)
      _ = N * q ^ 100 := by ring
  have unit_shift_lemma : 100 ≤ N * q :=
    le_trans (by omega) (Nat.le_mul_of_pos_left q (le_trans Nat.one_le_two_pow (nsmul_2 h)))
  omega
end integer_matrix_height_bounds

end lattice_matching_encoding
end
end entropy_decomposition_determinant.circuit_complexity_encoding
