import Proofs.witt_vector_valuation_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure polynomial_variable_generators
open Fintype (card)

namespace main_valuation_bounds

theorem card_bounded {s r : ℕ} {φ : Type} [Fintype φ] {g : ℕ} (hsr : s + r ≤ g)
    (hφ : card φ ≤ g) : card (simplified_variable_index_type s r φ) ≤ (g + 2) ^ 3 := by
  simp only [simplified_variable_index_type, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  have h1 : (s + 1) * card φ * (s + r) ≤ (g + 1) * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hφ) hsr
  nlinarith

theorem preserved_under_cardinality_polynomial_bounds (hL : polynomial_l1_norm_height) (hF : product_valuation_bound_witt_vector_valuation_filtration_3) (hU : polynomial_height_bounds_3)
    {s r D W T θ e t g : ℕ} {φ : Type} [Fintype φ] {P : elimination_data_witt_vector_valuation_filtration_3 s r φ} {𝓛 : system_data (Fin s) r}
    (hP : bounded_complexity_condition_witt_vector_valuation_filtration_3 D W T θ e t g P 𝓛) (k : simplified_variable_index_type s r φ → ℕ) (a : Poly 𝓛.γ s r φ) (b : ℕ)
    (ha : bounded_height_number_field_conditions b a) : bounded_height_number_field_conditions (b + 9 * (g + 2) ^ 7) (choose_rep P 𝓛 g k a) := by
  have hc : card (simplified_variable_index_type s r φ) ≤ (g + 2) ^ 3 :=
    card_bounded (by have := hP.2.2; omega) (by have := hP.2.2; omega)
  have h := hF hL _ _ (indexed_polynomial_family P 𝓛) a (fin_to_finsupp_degree_vector g) (3 * (g + 2) ^ 2) b k ha
    (hU hL s r D W T θ e t g φ P 𝓛 hP)
  refine (hL _ Empty _ _ _ 0).1 ?_ h
  have : card (simplified_variable_index_type s r φ) * (fin_to_finsupp_degree_vector g * (3 * (g + 2) ^ 2)) ≤
      (g + 2) ^ 3 * (fin_to_finsupp_degree_vector g * (3 * (g + 2) ^ 2)) := Nat.mul_le_mul_right _ hc
  have h_weight_3 : (g + 2) ^ 3 * (fin_to_finsupp_degree_vector g * (3 * (g + 2) ^ 2)) = 9 * (g + 2) ^ 7 := by
    simp only [fin_to_finsupp_degree_vector]; ring
  omega

theorem ten_g_plus_two_pow7_le_pow20 (g : ℕ) : 10 * (g + 2) ^ 7 ≤ (g + 2) ^ 20 := by
  have h2 : 2 ^ 13 ≤ (g + 2) ^ 13 := Nat.pow_le_pow_left (by omega) 13
  have : (g + 2) ^ 20 = (g + 2) ^ 13 * (g + 2) ^ 7 := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ (by omega)

end main_valuation_bounds

open main_valuation_bounds in
theorem holds_witt_vector_valuation_filtration_3_2 : main_valuation_bounds := by
  intro hL hF hU s r D W T θ e t g φ _ P 𝓛 hP
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have eval_sum_result := ten_g_plus_two_pow7_le_pow20 g
  refine ⟨?_, fun k a ha => ?_⟩
  · have h1 : bounded_height_number_field_conditions 0 (1 : Poly 𝓛.γ s r φ) := by
      have := (hL (𝓛.γ ⊕ variable_index_type_polynomial_variable_generators s r φ) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      simpa using this
    have h := preserved_under_cardinality_polynomial_bounds hL hF hU hP (fun _ => 0) 1 0 h1
    have hd : choose_rep P 𝓛 g (fun _ => 0) 1 = mk_n_pair P 𝓛 g := by
      simp [choose_rep, mk_n_pair]
    rw [hd] at h
    exact (hL _ Empty _ _ _ 0).1 (by omega) h
  · have h := preserved_under_cardinality_polynomial_bounds hL hF hU hP k a _ ha
    exact (hL _ Empty _ _ _ 0).1 (by omega) h

end bounded_height_framework_2.witt_vector_valuation_filtration
