import Proofs.witt_vector_valuation_bounds

namespace bounded_height_framework_2.witt_vector_valuation_filtration
open Fintype (card)
open polynomial_variable_generators (variable_index_type_polynomial_variable_generators)

namespace variable_index_cardinality_cubic_bound

theorem variable_index_type_cardinality_formula (s r : ℕ) (φ : Type) [Fintype φ] :
    card (variable_index_type_polynomial_variable_generators s r φ) =
      (s + r) + (s + r) * s + 3 + (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) := by
  simp only [variable_index_type_polynomial_variable_generators, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  ring

theorem cubic_bound_s_plus_one {s n : ℕ} (h : s ≤ n) : (s + 1) * (n ^ 2 + n) ≤ (n + 2) ^ 3 := by
  have h1 : (s + 1) * (n ^ 2 + n) ≤ (n + 1) * (n ^ 2 + n) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
  nlinarith [Nat.zero_le n]

theorem iterate_bound_sum_product {s n : ℕ} (h : s ≤ n) : n + n * s + 3 ≤ (n + 2) ^ 3 := by
  have h1 : n * s ≤ n * n := Nat.mul_le_mul_left _ h
  nlinarith [Nat.zero_le n]

end variable_index_cardinality_cubic_bound

theorem cardinality_bound_conjecture_witt_vector_valuation_filtration_3_2 : variable_index_cardinality_cubic_bound := by
  intro s r φ _
  rw [variable_index_cardinality_cubic_bound.variable_index_type_cardinality_formula]
  have hs : s ≤ s + r := Nat.le_add_right s r
  have h1 := variable_index_cardinality_cubic_bound.cubic_bound_s_plus_one (n := s + r) hs
  have h2 := variable_index_cardinality_cubic_bound.iterate_bound_sum_product (n := s + r) hs
  have h3 : (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) ≤ card φ * (s + r + 2) ^ 3 := by
    calc (s + 1) * card φ * ((s + r) ^ 2 + (s + r))
        = card φ * ((s + 1) * ((s + r) ^ 2 + (s + r))) := by ring
      _ ≤ card φ * (s + r + 2) ^ 3 := Nat.mul_le_mul_left _ h1
  nlinarith

end bounded_height_framework_2.witt_vector_valuation_filtration
