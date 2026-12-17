module

public import Proofs.tree_index_constructions

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.weighted_index_constructions
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w N τ C₁ s : ℕ} {J coproduct_type : Type} [Fintype J] [Fintype coproduct_type]

lemma card_eq_2x_plus_4 : card (bool_prod_fin_succ2 x) = 2 * (x + 2) := by simp
lemma card_eq_3x_plus_7 : card (nested_sum_type_x x) = 3 * x + 7 := by simp; omega
lemma card_extended_sum_type_bound (h : 3 * x + 7 ≤ w) : card (lie_ideal_dimension_bounds x w) ≤ 2 * (x + 2) * w := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.zero_le (x * w)]
lemma card_monomial_sum_structure_bound : card (approx_condition_A x w) ≤ 2 * (x + 2) ^ 2 * w := by
  have := sum_le_card_nsmul (univ : Finset (Fin (x + 2))) (fun c => c.1 * w) ((x + 2) * w) fun c _ =>
    Nat.mul_le_mul_right _ c.2.le
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin, card_univ, smul_eq_mul] at *
  linarith
lemma card_vector_space_over_unit_bound (hN : card J ≤ N) : card (bounded_height_hom_structure J x) ≤ 5 * (x + 2) * N := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul_left x hN, Nat.zero_le (x * N)]
lemma card_triple_product_bound (hN : card J ≤ N) : card (bool_prod_fin_succ2 x × J × index_type_circuit_complexity_encoding_2 (x + 1)) ≤ 20 * (x + 2) ^ 2 * N := by
  have : card (index_type_circuit_complexity_encoding_2 (x + 1)) ≤ 10 * (x + 2) := by simp; omega
  rw [Fintype.card_prod, Fintype.card_prod J, card_eq_2x_plus_4]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN this)).trans_eq (by ring)
lemma card_pointwise_equivariance_bound (hN : card J ≤ N) : card (pointwise_equivariance J x) ≤ 100 * (x + 2) ^ 2 * N := by
  have := card_triple_product_bound (x := x) hN
  have : card (Option (is_real_vector x) × J) ≤ 2 * (x + 2) ^ 2 * N := by
    rw [Fintype.card_prod]; exact Nat.mul_le_mul (by simp; nlinarith) hN
  rw [Fintype.card_sum]; linarith [Nat.zero_le ((x + 2) ^ 2 * N)]
lemma x_plus_two_le_square_weighted_index_constructions_2 : x + 2 ≤ (x + 2) ^ 2 := Nat.le_self_pow two_ne_zero _

lemma combined_index_type_cardinality_bound (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) (h' : τ + C₁ + 2 ≤ w) :
    card (index_type_main J x w) + card (index_type_option J (Fin (τ + C₁)) x w) ≤ 100 * (x + 2) ^ 2 * N * w := by
  have a1 := Nat.mul_le_mul hN (add_le_add ((card_extended_sum_type_bound h).trans (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 x_plus_two_le_square_weighted_index_constructions_2)))
    (card_monomial_sum_structure_bound (x := x) (w := w)))
  have a2 := Nat.mul_le_mul ((card_vector_space_over_unit_bound (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 x_plus_two_le_square_weighted_index_constructions_2)))
    (show 1 ≤ w by omega)
  have a3 := Nat.mul_le_mul (card_triple_product_bound (x := x) hN)
    (show card ((Bool ⊕ Fin (τ + C₁)) ⊕ Fin w) ≤ 2 * w by simp; omega)
  rw [Fintype.card_prod, mul_assoc, ← Fintype.card_prod (J × _)] at a3
  rw [Fintype.card_sum, Fintype.card_sum (α := bool_prod_fin_succ2 x × _), Fintype.card_prod J, Fintype.card_sum (α := lie_ideal_dimension_bounds x w),
    Fintype.card_prod Bool (bounded_height_hom_structure J x), Fintype.card_prod (bool_prod_fin_succ2 x), Fintype.card_bool]
  linarith [Nat.zero_le ((x + 2) ^ 2 * N * w)]

lemma card_bound_weighted_index_constructions_2 (hN : card J ≤ N) (hT : card coproduct_type ≤ τ) : card (dimension_parameters J coproduct_type x) ≤ 100 * (x + 2) ^ 2 * N * (τ + 1) := by
  have t : 1 ≤ τ + 1 := by omega
  have a1 := Nat.mul_le_mul hN (show card (Bool ⊕ coproduct_type) ≤ (x + 2) ^ 2 * (τ + 1) by
    have := Nat.mul_le_mul_right (τ + 1) (x_plus_two_le_square_weighted_index_constructions_2 (x := x)); simp; nlinarith [Nat.zero_le (x * τ)])
  have a2 := Nat.mul_le_mul (Nat.mul_le_mul hN (show card (nested_sum_type_x x) ≤ 4 * (x + 2) ^ 2 by
    have := x_plus_two_le_square_weighted_index_constructions_2 (x := x); rw [card_eq_3x_plus_7]; omega)) t
  have a3 := Nat.mul_le_mul (card_triple_product_bound (x := x) hN) t
  have a_le_t_minus_invR_times_J_with_Q := Nat.mul_le_mul ((card_vector_space_over_unit_bound (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 x_plus_two_le_square_weighted_index_constructions_2))) t
  rw [Fintype.card_sum, Fintype.card_sum (α := J × _), Fintype.card_sum (α := bool_prod_fin_succ2 x × _),
    Fintype.card_sum (α := Bool × _), Fintype.card_prod J, Fintype.card_prod J (nested_sum_type_x x), Fintype.card_prod Bool,
    Fintype.card_bool]
  linarith [Nat.zero_le ((x + 2) ^ 2 * N * (τ + 1))]

lemma polynomial_power_inequality_witt_vector_valuation_filtration_3 (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) : card (Bool × bounded_height_hom_structure J x) + (card (Bool × bounded_height_hom_structure J x) +
    (card J * (200 * (s + x * w + card (lie_ideal_dimension_bounds x w) + card (approx_condition_A x w))) + card (bool_prod_fin_succ2 x) * (C₁ * N * (s + w)))) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have q := x_plus_two_le_square_weighted_index_constructions_2 (x := x)
  have a1 : s + x * w + card (lie_ideal_dimension_bounds x w) + card (approx_condition_A x w) ≤ 5 * (x + 2) ^ 2 * (s + w) := by
    have := card_extended_sum_type_bound h; have := card_monomial_sum_structure_bound (x := x) (w := w)
    nlinarith [Nat.mul_le_mul_right w q, Nat.mul_le_mul_right s q, Nat.zero_le (x * s)]
  have a2 := Nat.mul_le_mul ((card_vector_space_over_unit_bound (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 q)))
    (show 1 ≤ s + w by omega)
  rw [Fintype.card_prod Bool, Fintype.card_bool, card_eq_2x_plus_4]
  linarith [Nat.mul_le_mul hN a1, Nat.mul_le_mul_right (C₁ * N * (s + w)) q, Nat.zero_le ((x + 2) ^ 2 * N * (s + w)),
    Nat.zero_le ((x + 2) ^ 2 * (C₁ * N * (s + w)))]

lemma approximation_conjugate_bound (hN : card J ≤ N) : card J * (2 * s) + card (bool_prod_fin_succ2 x) * (C₁ * N * (s + w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) ∧ card J * (2 * s) + card (bool_prod_fin_succ2 x) * (N * ((x + 1) * w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have q := x_plus_two_le_square_weighted_index_constructions_2 (x := x)
  have a1 := Nat.mul_le_mul hN (show 2 * s ≤ (x + 2) ^ 2 * (s + w) from Nat.mul_le_mul (by omega) (by omega))
  have a2 := Nat.mul_le_mul_left (2 * (x + 2) * N) (show (x + 1) * w ≤ (x + 2) * (s + w) from
    Nat.mul_le_mul (by omega) (by omega))
  rw [card_eq_2x_plus_4]
  constructor <;> linarith [Nat.mul_le_mul_right (C₁ * N * (s + w)) q, Nat.zero_le ((x + 2) ^ 2 * N * (s + w)),
    Nat.zero_le ((x + 2) ^ 2 * (C₁ * N * (s + w))), Nat.zero_le ((x + 2) * (C₁ * N * (s + w)))]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.weighted_index_constructions
