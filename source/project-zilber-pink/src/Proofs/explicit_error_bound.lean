import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.dirichlet_series_mangoldt
import Proofs.von_mangoldt_sum_bounds
import Proofs.zeta_asymptotic_bound
import Proofs.von_mangoldt_sum_bound

namespace invariant_function_structure
namespace zeta_zero_counting_bounds

open Complex

theorem explicit_formula_error_bound (a b : ℕ → ℝ) (l n : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (ha : ∀ k : ℕ, 0 ≤ a k) (ha0 : a 0 = 0) (imaginary_part_inequality : a 1 = 0)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (uniform_height_bound_for_large_k : ∀ k : ℕ, k.Prime → b k = a k * Real.log k)
    (h_max_with_property : ∀ k : ℕ, b k ≤ n * ArithmeticFunction.vonMangoldt k)
    (hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, b k - t| ≤ auxiliary_function_x l n 1 t + 2 * l * Real.log t) (x : ℝ) (hx : 2 ≤ x) :
    |∑ k ∈ Finset.Iic ⌊x⌋₊, a k - alternating_bilinear_trace_nondegenerate x| ≤ 3 / 2 * √x * (l + n * Real.log x) := by
  rcases le_or_gt x 3000 with h | h
  · exact explicit_bound_sum_approximation a b l n hl hn ha ha0 imaginary_part_inequality hb uniform_height_bound_for_large_k h_max_with_property x hx h
  · have pow_k_eq_16 : (16 : ℝ) ≤ x := by linarith
    exact (sum_a_approximates_main_term                     a b l n hl hn ha ha0 imaginary_part_inequality hb uniform_height_bound_for_large_k h_max_with_property hψ x pow_k_eq_16).trans
      (asymptotic_upper_bound l                       n x hl hn h.le)

end zeta_zero_counting_bounds
end invariant_function_structure
