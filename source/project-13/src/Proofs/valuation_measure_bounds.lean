import Proofs.constant_shift_index
import Proofs.witt_vector_valuation_rename

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system

namespace filtered_module_valuation_bounds

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem valuation_of_sum_expansion (ω : ι → ℝ) (a : grid_index_type dep) :
    degree_2 p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * monomial_weight p v) := by
  simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

end gen

section measure_combination_four_points
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem measure_combination_four_points {Q : computable_with_exp_bound K (ring_dim r m)} (ω : index_type_convenience r → ℝ) (hω : ∀ x, 0 ≤ ω x) {A B : ℝ}
    (h1 : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K (indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_two}) A)
    (h2 : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K (indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_three}) A)
    (h3 : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K (indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_zero_index_type_convenience}) B)
    (h4 : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K (indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_one_index_type_convenience}) B)
    (h5 : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K (indicator_function_graded_ideal_witt_constructions ({index_type_convenience.index_two, index_type_convenience.index_three, index_type_convenience.index_zero_index_type_convenience, index_type_convenience.index_one_index_type_convenience}ᶜ)) 0) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K ω (ω index_type_convenience.index_two * A + ω index_type_convenience.index_three * A + ω index_type_convenience.index_zero_index_type_convenience * B + ω index_type_convenience.index_one_index_type_convenience * B) := by
  classical
  have hS : 0 ≤ ∑ y, ω y := Finset.sum_nonneg fun y _ => hω y
  have hle : ∀ x, ω x ≤ ω index_type_convenience.index_two * indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_two} x + ω index_type_convenience.index_three * indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_three} x + ω index_type_convenience.index_zero_index_type_convenience * indicator_function_graded_ideal_witt_constructions
      {index_type_convenience.index_zero_index_type_convenience} x +
      ω index_type_convenience.index_one_index_type_convenience * indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_one_index_type_convenience} x + (∑ y, ω y) * indicator_function_graded_ideal_witt_constructions ({index_type_convenience.index_two, index_type_convenience.index_three, index_type_convenience.index_zero_index_type_convenience, index_type_convenience.index_one_index_type_convenience}ᶜ) x := by
    intro x
    have n1 := mul_nonneg (hω index_type_convenience.index_two) (witt_filtration_valuation_bound.weight_nonneg_witt_filtration_valuation_bound {index_type_convenience.index_two} x)
    have shift_two := mul_nonneg (hω index_type_convenience.index_three) (witt_filtration_valuation_bound.weight_nonneg_witt_filtration_valuation_bound {index_type_convenience.index_three} x)
    have degree_triple := mul_nonneg (hω index_type_convenience.index_zero_index_type_convenience) (witt_filtration_valuation_bound.weight_nonneg_witt_filtration_valuation_bound {index_type_convenience.index_zero_index_type_convenience} x)
    have square_cubic_bound := mul_nonneg (hω index_type_convenience.index_one_index_type_convenience) (witt_filtration_valuation_bound.weight_nonneg_witt_filtration_valuation_bound {index_type_convenience.index_one_index_type_convenience} x)
    have triple_product_cubic_bound := mul_nonneg hS (witt_filtration_valuation_bound.weight_nonneg_witt_filtration_valuation_bound ({index_type_convenience.index_two, index_type_convenience.index_three, index_type_convenience.index_zero_index_type_convenience, index_type_convenience.index_one_index_type_convenience}ᶜ) x)
    by_cases hx : x ∈ ({index_type_convenience.index_two, index_type_convenience.index_three, index_type_convenience.index_zero_index_type_convenience, index_type_convenience.index_one_index_type_convenience} : Finset (index_type_convenience r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have : indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_two} (index_type_convenience.index_two : index_type_convenience r) = 1 := by simp [indicator_function_graded_ideal_witt_constructions]
        rw [this] at n1 ⊢; linarith
      · have : indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_three} (index_type_convenience.index_three : index_type_convenience r) = 1 := by simp [indicator_function_graded_ideal_witt_constructions]
        rw [this] at shift_two ⊢; linarith
      · have : indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_zero_index_type_convenience} (index_type_convenience.index_zero_index_type_convenience : index_type_convenience r) = 1 := by simp [indicator_function_graded_ideal_witt_constructions]
        rw [this] at degree_triple ⊢; linarith
      · have : indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_one_index_type_convenience} (index_type_convenience.index_one_index_type_convenience : index_type_convenience r) = 1 := by simp [indicator_function_graded_ideal_witt_constructions]
        rw [this] at square_cubic_bound ⊢; linarith
    · have : indicator_function_graded_ideal_witt_constructions ({index_type_convenience.index_two, index_type_convenience.index_three, index_type_convenience.index_zero_index_type_convenience, index_type_convenience.index_one_index_type_convenience}ᶜ) x = 1 := by
        show (if x ∈ ({index_type_convenience.index_two, index_type_convenience.index_three, index_type_convenience.index_zero_index_type_convenience, index_type_convenience.index_one_index_type_convenience}ᶜ : Finset (index_type_convenience r)) then (1 : ℝ) else 0) = 1
        exact if_pos (Finset.mem_compl.2 hx)
      rw [this] at triple_product_cubic_bound ⊢
      have := Finset.single_le_sum (fun y _ => hω y) (Finset.mem_univ x)
      linarith
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  have e : degree_2 p (fun x => ω index_type_convenience.index_two * indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_two} x + ω index_type_convenience.index_three * indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_three} x + ω index_type_convenience.index_zero_index_type_convenience * indicator_function_graded_ideal_witt_constructions
      {index_type_convenience.index_zero_index_type_convenience} x +
      ω index_type_convenience.index_one_index_type_convenience * indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_one_index_type_convenience} x + (∑ y, ω y) * indicator_function_graded_ideal_witt_constructions ({index_type_convenience.index_two, index_type_convenience.index_three, index_type_convenience.index_zero_index_type_convenience, index_type_convenience.index_one_index_type_convenience}ᶜ) x) a =
      ω index_type_convenience.index_two * degree_2 p (indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_two}) a + ω index_type_convenience.index_three * degree_2 p (indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_three}) a + ω index_type_convenience.index_zero_index_type_convenience * degree_2 p
          (indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_zero_index_type_convenience}) a +
      ω index_type_convenience.index_one_index_type_convenience * degree_2 p (indicator_function_graded_ideal_witt_constructions {index_type_convenience.index_one_index_type_convenience}) a + (∑ y, ω y) * degree_2 p
          (indicator_function_graded_ideal_witt_constructions ({index_type_convenience.index_two, index_type_convenience.index_three, index_type_convenience.index_zero_index_type_convenience, index_type_convenience.index_one_index_type_convenience}ᶜ)) a := by
    simp only [valuation_of_sum_expansion, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have ceiling_quotient_formula := mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h1 a ha) (hω index_type_convenience.index_two)
  have degree_formula_local_embedding_approximation := mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h2 a ha) (hω index_type_convenience.index_three)
  have unit_shift_lemma := mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h3 a ha) (hω index_type_convenience.index_zero_index_type_convenience)
  have pair_four_eq_neg := mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h4 a ha) (hω index_type_convenience.index_one_index_type_convenience)
  have pair_five_eq_inv := mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h5 a ha) hS
  have := weighted_sum_monotone_in_weights (p := p) hle a
  rw [e] at this
  linarith

end measure_combination_four_points

end filtered_module_valuation_bounds

end bounded_height_framework.A
