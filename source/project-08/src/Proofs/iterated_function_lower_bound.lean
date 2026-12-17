module
public import Proofs.integral_point_height_bounds
import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.Integral
open NumberField Height Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data valuation_height_bounds_4.heights_valuations_kahler

theorem iterated_function_lower_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    n * G (2 * n + r + 6) + 2 * n + 4 ≤ G^[99] (n + r) ∧
    G n ^ (2 * (2 * n + r + 7)) * n * 16 * 3 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) ≤ G^[99] (n + r) ∧
    2 * (2 * n + r + 7) * G n + n + 1 ≤ G^[99] (n + r) := by
  obtain ⟨-, -, -, hmono, h_growth_3, -⟩ := growth_hierarchy_axioms_holds G hG
  obtain ⟨b, hb⟩ : ∃ b, b = n + r := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * n + r + 7 := ⟨_, rfl⟩
  rw [← hb, ← ha]
  have h_g_monotone : G (2 * n + r + 6) ≤ G a := hG.1 (by omega)
  have up : ∀ {x : ℕ} (i j : ℕ), x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b :=
    fun i j hx hij => hx.trans (hmono i j b b hij le_rfl)
  have quadratic_form_real_part_nonnegativity : n ≤ G^[0] b := by simp only [Function.iterate_zero, id]; omega
  have hsq : 2 * b + 7 ≤ (b + 2) ^ 2 := by nlinarith
  have imaginary_part_inequality : a ≤ G^[1] b := by
    rw [Function.iterate_one]
    calc a ≤ 2 * b + 7 := by omega
      _ ≤ (b + 2) ^ 2 := hsq
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  have h_gap_strict : G n ≤ G^[3] b := up 1 3 (h_growth_3 0 b n n quadratic_form_real_part_nonnegativity quadratic_form_real_part_nonnegativity).2.2.2.2.2 (by omega)
  have analytic_equiv_property_implication : a ≤ G^[3] b := up 1 3 imaginary_part_inequality (by omega)
  have hn3 : n ≤ G^[3] b := up 0 3 quadratic_form_real_part_nonnegativity (by omega)
  have w_analytic_at : G a ≤ G^[3] b := up 2 3 (h_growth_3 1 b a a imaginary_part_inequality imaginary_part_inequality).2.2.2.2.2 (by omega)
  have h_abs_bound_2 : 2 * a ≤ G^[4] b := by rw [two_mul]; exact (h_growth_3 3 b a a analytic_equiv_property_implication analytic_equiv_property_implication).1
  refine ⟨?_, ?_, ?_⟩
  · have h1 : n * G a ≤ G^[4] b := (h_growth_3 3 b n _ hn3 w_analytic_at).2.1
    have h2 : n * G a + a ≤ G^[5] b := (h_growth_3 4 b _ a h1 (up 3 4 analytic_equiv_property_implication (by omega))).1
    calc n * G (2 * n + r + 6) + 2 * n + 4 ≤ n * G a + a := by
          have := Nat.mul_le_mul_left n h_g_monotone; omega
      _ ≤ G^[5] b := h2
      _ ≤ G^[99] b := up 5 99 le_rfl (by omega)
  · have h1 : G n ^ (2 * a) ≤ G^[5] b := (h_growth_3 4 b _ _ (up 3 4 h_gap_strict (by omega)) h_abs_bound_2).2.2.1
    have h2 : G n ^ (2 * a) * n ≤ G^[6] b := (h_growth_3 5 b _ _ h1 (up 3 5 hn3 (by omega))).2.1
    have h3 : G n ^ (2 * a) * n * (2 * a) ≤ G^[7] b := (h_growth_3 6 b _ _ h2 (up 4 6 h_abs_bound_2 (by omega))).2.1
    have h4 : a * G a ≤ G^[4] b := (h_growth_3 3 b _ _ analytic_equiv_property_implication w_analytic_at).2.1
    have h5 : 2 * (a * G a) ≤ G^[5] b := by rw [two_mul]; exact (h_growth_3 4 b _ _ h4 h4).1
    have reduction_coordinate_height_dichotomy : 2 ^ (2 * (a * G a)) ≤ G^[7] b := up 6 7 (h_growth_3 5 b _ _ h5 h5).2.2.2.1 (by omega)
    have h7 : G n ^ (2 * a) * n * (2 * a) * 2 ^ (2 * (a * G a)) ≤ G^[8] b := (h_growth_3 7 b _ _ h3 reduction_coordinate_height_dichotomy).2.1
    have h_positivity_bound : 3 ^ (a * G a) ≤ 2 ^ (2 * (a * G a)) := by
      rw [pow_mul (2 : ℕ) 2 (a * G a)]; exact Nat.pow_le_pow_left (by norm_num : 3 ≤ 2 ^ 2) _
    calc G n ^ (2 * a) * n * 16 * 3 ^ (a * G a)
        ≤ G n ^ (2 * a) * n * (2 * a) * 2 ^ (2 * (a * G a)) := by
          gcongr; omega
      _ ≤ G^[8] b := h7
      _ ≤ G^[99] b := up 8 99 le_rfl (by omega)
  · have h1 : 2 * a * G n ≤ G^[5] b := (h_growth_3 4 b _ _ h_abs_bound_2 (up 3 4 h_gap_strict (by omega))).2.1
    have h2 : 2 * a * G n + a ≤ G^[6] b := (h_growth_3 5 b _ _ h1 (up 3 5 analytic_equiv_property_implication (by omega))).1
    calc 2 * a * G n + n + 1 ≤ 2 * a * G n + a := by omega
      _ ≤ G^[6] b := h2
      _ ≤ G^[99] b := up 6 99 le_rfl (by omega)

end valuation_height_bounds_4.Integral
