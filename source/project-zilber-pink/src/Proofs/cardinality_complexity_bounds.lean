module
public import Proofs.lattice_encoding_matching

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section

namespace lattice_matching_encoding
variable {𝓛 : complex_structure_circuit_complexity_encoding} {N q s : ℕ}

def integer_matrix_height_bounds (𝓛 : complex_structure_circuit_complexity_encoding) (N : ℕ) : Prop :=
  card 𝓛.index_data_spec * (card 𝓛.AuxiliaryDataStructure + card 𝓛.bounded_by_s_class) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.triangular_group_structure + 𝓛.semiconj_map + 1) ≤ N

private lemma tuple_x (n : ℕ) : card (bool_vec n) = 2 ^ n := by
  simp [bool_vec]

namespace integer_matrix_height_bounds
variable (h : integer_matrix_height_bounds 𝓛 N)
include h
lemma curry_at_pair : card (𝓛.index_data_spec × 𝓛.bounded_by_s_class) + card (transcendence_setup_transcendence_approximation_main 𝓛) ≤ N := by
  simp only [integer_matrix_height_bounds, transcendence_setup_transcendence_approximation_main, complex_structure_circuit_complexity_encoding.index_data_spec, Fintype.card_prod, Fintype.card_fin, tuple_x, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma image_finset_under_embedding_dense_module_evaluation : card 𝓛.seminorm_structure + 1 ≤ 2 * N := by
  simp only [integer_matrix_height_bounds, complex_structure_circuit_complexity_encoding.index_data_spec, complex_structure_circuit_complexity_encoding.seminorm_structure, complex_structure_circuit_complexity_encoding.height_pi_product, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, tuple_x] at h ⊢
  ring_nf at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma product_cardinality_le_N : card 𝓛.index_data_spec * card 𝓛.AuxiliaryDataStructure ≤ N := by
  simp only [integer_matrix_height_bounds, complex_structure_circuit_complexity_encoding.index_data_spec, Fintype.card_prod, Fintype.card_fin, tuple_x, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma nsmul_2 : 2 ^ 𝓛.T ≤ N := by
  simp only [integer_matrix_height_bounds, complex_structure_circuit_complexity_encoding.index_data_spec, Fintype.card_prod, Fintype.card_fin, tuple_x, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega

variable {structure_equiv_lift : Type} [Fintype structure_equiv_lift]
lemma conditional_field_construction (h3 : card structure_equiv_lift + 2 * 𝓛.T + 4 ≤ q) :
    card 𝓛.index_data_spec * card (𝓛.AuxiliaryDataStructure ⊕ 𝓛.bounded_by_s_class × ((Bool ⊕ 𝓛.hensel_lift_structure) ⊕ Option structure_equiv_lift ⊕ Unit)) ≤ N * q := by
  have hx : card (𝓛.AuxiliaryDataStructure ⊕ 𝓛.bounded_by_s_class × ((Bool ⊕ 𝓛.hensel_lift_structure) ⊕ Option structure_equiv_lift ⊕ Unit)) ≤ (card 𝓛.AuxiliaryDataStructure + card 𝓛.bounded_by_s_class) * q := by
    simp only [complex_structure_circuit_complexity_encoding.hensel_lift_structure, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_option, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul_left (card 𝓛.bounded_by_s_class) h3]
  have : card 𝓛.index_data_spec * (card 𝓛.AuxiliaryDataStructure + card 𝓛.bounded_by_s_class) ≤ N := le_trans (Nat.le_add_right _ _) h
  calc _ ≤ card 𝓛.index_data_spec * ((card 𝓛.AuxiliaryDataStructure + card 𝓛.bounded_by_s_class) * q) := Nat.mul_le_mul_left _ hx
    _ ≤ N * q := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ this
lemma card_bound_type_b (h3 : 2 * 𝓛.T + 1 ≤ q) : card ((𝓛.index_data_spec × 𝓛.bounded_by_s_class) × Option 𝓛.hensel_lift_structure) ≤ N * q := by
  rw [Fintype.card_prod (𝓛.index_data_spec × 𝓛.bounded_by_s_class) (Option 𝓛.hensel_lift_structure), Fintype.card_option]
  have := curry_at_pair h
  calc card (𝓛.index_data_spec × 𝓛.bounded_by_s_class) * (card 𝓛.hensel_lift_structure + 1) ≤ card (𝓛.index_data_spec × 𝓛.bounded_by_s_class) * q :=
        Nat.mul_le_mul_left _ (by simp only [complex_structure_circuit_complexity_encoding.hensel_lift_structure, Fintype.card_sum, Fintype.card_fin]; omega)
    _ ≤ N * q := Nat.mul_le_mul_right _ (by omega)
lemma tensor_step_sup (h3 : 𝓛.b + 1 ≤ q) : card (𝓛.seminorm_structure × Option (Fin 𝓛.b)) ≤ 2 * (N * q) := by
  rw [Fintype.card_prod 𝓛.seminorm_structure (Option (Fin 𝓛.b)), Fintype.card_option, Fintype.card_fin]
  have := image_finset_under_embedding_dense_module_evaluation h
  calc card 𝓛.seminorm_structure * (𝓛.b + 1) ≤ card 𝓛.seminorm_structure * q := Nat.mul_le_mul_left _ h3
    _ ≤ (2 * N) * q := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * (N * q) := by ring
lemma card_bound_option (h3 : card structure_equiv_lift + 1 ≤ q) : card (Fin (card (transcendence_setup_transcendence_approximation_main 𝓛)) × Option structure_equiv_lift) ≤ N * q := by
  rw [Fintype.card_prod (Fin (card (transcendence_setup_transcendence_approximation_main 𝓛))) (Option structure_equiv_lift), Fintype.card_option, Fintype.card_fin]
  have := curry_at_pair h
  calc card (transcendence_setup_transcendence_approximation_main 𝓛) * (card structure_equiv_lift + 1) ≤ card (transcendence_setup_transcendence_approximation_main 𝓛) * q := Nat.mul_le_mul_left _ h3
    _ ≤ N * q := Nat.mul_le_mul_right _ (by omega)
lemma card_bound_large_sum (h3 : 𝓛.b + 2 * 𝓛.T + 1 ≤ q) :
    card (bool_vec 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.W_x_T_l) × (𝓛.AuxiliaryDataStructure ⊕ 𝓛.bounded_by_s_class × Option 𝓛.hensel_lift_structure) ⊕
      (𝓛.height_pi_product ⊕ Fin 𝓛.triangular_group_structure × Bool ⊕ Fin 𝓛.semiconj_map) × Option (Fin 𝓛.b))) ≤ 5 * (N * q) := by
  have e : card (bool_vec 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.W_x_T_l) × (𝓛.AuxiliaryDataStructure ⊕ 𝓛.bounded_by_s_class × Option 𝓛.hensel_lift_structure) ⊕
      (𝓛.height_pi_product ⊕ Fin 𝓛.triangular_group_structure × Bool ⊕ Fin 𝓛.semiconj_map) × Option (Fin 𝓛.b))) = card 𝓛.index_data_spec * card 𝓛.AuxiliaryDataStructure + card ((𝓛.index_data_spec × 𝓛.bounded_by_s_class) × Option 𝓛.hensel_lift_structure) +
      card (𝓛.seminorm_structure × Option (Fin 𝓛.b)) + 2 ^ 𝓛.T := by
    simp only [complex_structure_circuit_complexity_encoding.index_data_spec, complex_structure_circuit_complexity_encoding.seminorm_structure, complex_structure_circuit_complexity_encoding.height_pi_product, complex_structure_circuit_complexity_encoding.hensel_lift_structure, Fintype.card_prod, Fintype.card_sum, Fintype.card_option,
      Fintype.card_fin, Fintype.card_bool, tuple_x]
    ring
  have := product_cardinality_le_N h
  have := card_bound_type_b h (q := q) (by omega)
  have := tensor_step_sup h (q := q) (by omega)
  have := nsmul_2 h
  have : N ≤ N * q := Nat.le_mul_of_pos_right _ (by omega)
  omega
lemma graph_inl_surjective (h3 : card structure_equiv_lift + 𝓛.b + 2 * 𝓛.T + 100 ≤ q) :
    card ((((𝓛.index_data_spec × (𝓛.AuxiliaryDataStructure ⊕ 𝓛.bounded_by_s_class × ((Bool ⊕ 𝓛.hensel_lift_structure) ⊕ Option structure_equiv_lift ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (transcendence_setup_transcendence_approximation_main 𝓛)) × Option structure_equiv_lift) ⊕
      (𝓛.index_data_spec × 𝓛.bounded_by_s_class) × Option 𝓛.hensel_lift_structure) ⊕ 𝓛.seminorm_structure × Option (Fin 𝓛.b)) +
    (s + 16 * 2 ^ card Empty + 3 * N * q ^ 4 + 3 * N * q ^ 4 + 3 * N * q ^ 4 +
      card (bool_vec 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.W_x_T_l) × (𝓛.AuxiliaryDataStructure ⊕ 𝓛.bounded_by_s_class × Option 𝓛.hensel_lift_structure) ⊕
        (𝓛.height_pi_product ⊕ Fin 𝓛.triangular_group_structure × Bool ⊕ Fin 𝓛.semiconj_map) × Option (Fin 𝓛.b)))) ≤ s + N * q ^ 100 := by
  have e : card ((((𝓛.index_data_spec × (𝓛.AuxiliaryDataStructure ⊕ 𝓛.bounded_by_s_class × ((Bool ⊕ 𝓛.hensel_lift_structure) ⊕ Option structure_equiv_lift ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (transcendence_setup_transcendence_approximation_main 𝓛)) × Option structure_equiv_lift) ⊕
      (𝓛.index_data_spec × 𝓛.bounded_by_s_class) × Option 𝓛.hensel_lift_structure) ⊕ 𝓛.seminorm_structure × Option (Fin 𝓛.b)) = card 𝓛.index_data_spec * card (𝓛.AuxiliaryDataStructure ⊕ 𝓛.bounded_by_s_class × ((Bool ⊕ 𝓛.hensel_lift_structure) ⊕ Option structure_equiv_lift ⊕ Unit)) + 1 +
      card (Fin (card (transcendence_setup_transcendence_approximation_main 𝓛)) × Option structure_equiv_lift) + card ((𝓛.index_data_spec × 𝓛.bounded_by_s_class) × Option 𝓛.hensel_lift_structure) +
      card (𝓛.seminorm_structure × Option (Fin 𝓛.b)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit]
  have eventually_property_c_at_top : 3 * N * q ^ 4 = 3 * (N * q ^ 4) := by ring
  rw [e, eventually_property_c_at_top, Fintype.card_empty, pow_zero]
  have := conditional_field_construction h (q := q) (structure_equiv_lift := structure_equiv_lift) (by omega)
  have := card_bound_option h (q := q) (structure_equiv_lift := structure_equiv_lift) (by omega)
  have := card_bound_type_b h (q := q) (by omega)
  have := tensor_step_sup h (q := q) (by omega)
  have := card_bound_large_sum h (q := q) (by omega)
  have hq : 2 ≤ q := by omega
  have matrix_right_inverse : N * q ≤ N * q ^ 4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) q)
  have matrix_left_inverse : 20 * (N * q ^ 4) ≤ N * q ^ 100 :=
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
