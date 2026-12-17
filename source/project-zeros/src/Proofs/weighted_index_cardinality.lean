module
public import Proofs.tree_index_constructions

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w N τ C₁ s : ℕ} {J coproduct_type : Type} [Fintype J] [Fintype coproduct_type]

lemma card_weighted_index_constructions_2 : card (bool_prod_fin_succ2 x) = 2 * (x + 2) := by
  simp [bool_prod_fin_succ2]
lemma card_weighted_index_constructions_3 : card (nested_sum_type_x x) = 3 * x + 7 := by
  simp [nested_sum_type_x, total_rank_sum, bool_prod_fin_succ2]; ring
lemma card_bound_weighted_index_constructions_3 (h : 3 * x + 7 ≤ w) : card (lie_ideal_dimension_bounds x w) ≤ 2 * (x + 2) * w := by
  simp [lie_ideal_dimension_bounds, nested_sum_type_x, total_rank_sum, bool_prod_fin_succ2]
  nlinarith
lemma card_bound_linear_in_w : card (approx_condition_A x w) ≤ 2 * (x + 2) ^ 2 * w := by
  simp only [approx_condition_A, index_pair_type_circuit_complexity_encoding, Fintype.card_prod, Fintype.card_sigma, Fintype.card_bool, Fintype.card_fin]
  have hs : ∑ c : Fin (x + 2), (c : ℕ) * w ≤ ∑ _c : Fin (x + 2), (x + 2) * w := by
    gcongr with c
    exact c.2.le
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
  nlinarith
lemma card_bound_linear_in_N (hN : card J ≤ N) : card (weight_support_and_adic_conditions J x) ≤ 5 * (x + 2) * N := by
  simp [weight_support_and_adic_conditions, bool_prod_fin_succ2]
  nlinarith [Nat.mul_le_mul_left (x + 2) hN]
lemma card_bound_product_triple (hN : card J ≤ N) : card (bool_prod_fin_succ2 x × J × index_type_circuit_complexity_encoding_2 (x + 1)) ≤ 20 * (x + 2) ^ 2 * N := by
  simp [bool_prod_fin_succ2, index_type_circuit_complexity_encoding_2]
  nlinarith [Nat.mul_le_mul hN (show 4 * (x + 1) + 6 + 4 ≤ 10 * (x + 2) by omega), Nat.zero_le x]
lemma card_bound_quadratic_in_x (hN : card J ≤ N) : card (option_product_coproduct_index J x) ≤ 100 * (x + 2) ^ 2 * N := by
  have e : card (option_product_coproduct_index J x) = (x + 4) * card J + card (bool_prod_fin_succ2 x × J × index_type_circuit_complexity_encoding_2 (x + 1)) := by
    simp only [option_product_coproduct_index, total_rank_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_bool,
      Fintype.card_fin]
    ring
  rw [e]
  have hj := card_bound_product_triple (x := x) hN
  have h1 : (x + 4) * card J ≤ 80 * (x + 2) ^ 2 * N :=
    Nat.mul_le_mul (show x + 4 ≤ 80 * (x + 2) ^ 2 by nlinarith) hN
  linarith
lemma x_plus_two_le_square_weighted_index_constructions_3 : x + 2 ≤ (x + 2) ^ 2 := by
  nlinarith

lemma card_bound_two_sets_times_w (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) (h' : τ + C₁ + 2 ≤ w) :
    card (tree_edge J x w) + card (differential_order J (Fin (τ + C₁)) x w) ≤ 100 * (x + 2) ^ 2 * N * w := by
  have hw : 1 ≤ w := by omega
  have e1 : card (tree_edge J x w) = card J * (card (lie_ideal_dimension_bounds x w) + card (approx_condition_A x w)) + 2 * card (weight_support_and_adic_conditions J x) := by
    simp only [tree_edge, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  have e2 : card (differential_order J (Fin (τ + C₁)) x w) =
      card (bool_prod_fin_succ2 x) * (card J * (4 * x + 14) * (τ + C₁ + w + 2)) + 2 * card (weight_support_and_adic_conditions J x) := by
    simp only [differential_order, indexed_product_type, index_type_circuit_complexity_encoding_2, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring
  rw [e1, e2, card_weighted_index_constructions_2]
  have h_eval_factor := card_bound_linear_in_N (x := x) hN
  have ceiling_quotient_formula : card J * (card (lie_ideal_dimension_bounds x w) + card (approx_condition_A x w)) ≤ N * (2 * (x + 2) * w + 2 * (x + 2) ^ 2 * w) :=
    Nat.mul_le_mul hN (Nat.add_le_add (card_bound_weighted_index_constructions_3 h) card_bound_linear_in_w)
  have degree_formula_local_embedding_approximation : 2 * (x + 2) * (card J * (4 * x + 14) * (τ + C₁ + w + 2)) ≤
      2 * (x + 2) * (N * (10 * (x + 2)) * (2 * w)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hN (by omega)) (by omega))
  have unit_shift_lemma : (x + 2) * N * w ≤ (x + 2) ^ 2 * N * w := Nat.mul_le_mul_right w (Nat.mul_le_mul_right N x_plus_two_le_square_weighted_index_constructions_3)
  have pair_four_eq_neg_2 : (x + 2) * N * 1 ≤ (x + 2) ^ 2 * N * w := Nat.mul_le_mul (Nat.mul_le_mul_right N x_plus_two_le_square_weighted_index_constructions_3) hw
  linarith

lemma card_bound_of_set_and_transform (hN : card J ≤ N) (hT : card coproduct_type ≤ τ) : card (is_norm_on_R2 J coproduct_type x) ≤ 100 * (x + 2) ^ 2 * N * (τ + 1) := by
  have e : card (is_norm_on_R2 J coproduct_type x) = card J * (2 + card coproduct_type) + card J * card (nested_sum_type_x x) +
      card (bool_prod_fin_succ2 x × J × index_type_circuit_complexity_encoding_2 (x + 1)) + 2 * card (weight_support_and_adic_conditions J x) + 2 * card (weight_support_and_adic_conditions J x) := by
    simp only [is_norm_on_R2, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    ring
  rw [e, card_weighted_index_constructions_3]
  have hj := card_bound_product_triple (x := x) hN
  have h_eval_factor := card_bound_linear_in_N (x := x) hN
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have m1 : card J * (2 + card coproduct_type) ≤ N * (τ + 2) := Nat.mul_le_mul hN (by omega)
  have double_poly_map : card J * (3 * x + 7) ≤ N * (4 * (x + 2) ^ 2) :=
    Nat.mul_le_mul hN (by nlinarith)
  have implication_chain_3 : N * τ ≤ (x + 2) ^ 2 * N * τ := Nat.mul_le_mul_right τ hP
  have galois_division_valuation : (x + 2) * N ≤ (x + 2) ^ 2 * N := Nat.mul_le_mul_right N x_plus_two_le_square_weighted_index_constructions_3
  nlinarith

lemma combined_card_bound (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) : card (Bool × weight_support_and_adic_conditions J x) + (card (Bool × weight_support_and_adic_conditions J x) +
    (card J * (200 * (s + x * w + card (lie_ideal_dimension_bounds x w) + card (approx_condition_A x w))) + card (bool_prod_fin_succ2 x) * (C₁ * N * (s + w)))) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have hw : 1 ≤ s + w := by omega
  have hB : card (Bool × weight_support_and_adic_conditions J x) ≤ 10 * (x + 2) * N := by
    rw [Fintype.card_prod, Fintype.card_bool]
    linarith [card_bound_linear_in_N (x := x) hN]
  have hi : 200 * (s + x * w + card (lie_ideal_dimension_bounds x w) + card (approx_condition_A x w)) ≤
      200 * (s + x * w + 2 * (x + 2) * w + 2 * (x + 2) ^ 2 * w) := by
    linarith [card_bound_weighted_index_constructions_3 h, card_bound_linear_in_w (x := x) (w := w)]
  have ring_int_embedding := Nat.mul_le_mul hN hi
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have hx : x ≤ (x + 2) ^ 2 := by nlinarith
  have aeval_ring_hom_transcendence_composite_result : (x + 2) * N * 1 ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul (Nat.mul_le_mul_right N x_plus_two_le_square_weighted_index_constructions_3) hw
  have j_cusp_form_discriminant_decay : N * s ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul hP (Nat.le_add_right s w)
  have h_main_implication : x * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N hx) (Nat.le_add_left w s)
  have commutator_prop_imp : (x + 2) * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N x_plus_two_le_square_weighted_index_constructions_3) (Nat.le_add_left w s)
  have h_exponential_bound : (x + 2) ^ 2 * N * w ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul_left _ (Nat.le_add_left w s)
  have h_mul_le_23 : (x + 2) * C₁ * N * (s + w) ≤ (x + 2) ^ 2 * C₁ * N * (s + w) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (Nat.mul_le_mul_right C₁ x_plus_two_le_square_weighted_index_constructions_3))
  have derivation_pair_in_closure := Nat.zero_le ((x + 2) ^ 2 * N * (s + w))
  have total_scale := Nat.zero_le ((x + 2) ^ 2 * C₁ * N * (s + w))
  rw [card_weighted_index_constructions_2]
  linarith

lemma sqrt_sum_bound_by_sqrt_product (hN : card J ≤ N) : card J * (2 * s) + card (bool_prod_fin_succ2 x) * (C₁ * N * (s + w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) ∧ card J * (2 * s) + card (bool_prod_fin_succ2 x) * (N * ((x + 1) * w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have ring_int_embedding : card J * (2 * s) ≤ N * (2 * s) := Nat.mul_le_mul_right _ hN
  have j_cusp_form_discriminant_decay : N * s ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul hP (Nat.le_add_right s w)
  have h_mul_le_23 : (x + 2) * C₁ * N * (s + w) ≤ (x + 2) ^ 2 * C₁ * N * (s + w) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (Nat.mul_le_mul_right C₁ x_plus_two_le_square_weighted_index_constructions_3))
  have h_mul_le_14 : (x + 2) * (x + 1) * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N (by nlinarith)) (Nat.le_add_left w s)
  have derivation_pair_in_closure := Nat.zero_le ((x + 2) ^ 2 * N * (s + w))
  have total_scale := Nat.zero_le ((x + 2) ^ 2 * C₁ * N * (s + w))
  rw [card_weighted_index_constructions_2]
  constructor <;> linarith

end
end entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
