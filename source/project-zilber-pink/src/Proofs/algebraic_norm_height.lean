import Proofs.minkowski_diophantine_approx
import Proofs.house_function_bounds

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.matrix_step_function_data_structure
open NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski

namespace height_log_norm_formula

variable {F : Type} [Field F] [NumberField F]

theorem log_abs_int_norm_eq (x : 𝓞 F) (hx : x ≠ 0) :
    bounded_height_framework.one_le_pow_2 (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 := bounded_height_framework.F.house_function_and_height_multiplicativity.norm_ge_one_for_nonzero_integer x hx
  unfold bounded_height_framework.one_le_pow_2
  rw [max_eq_right h1]

theorem log_abs_int_norm_eq_finrank_times_height (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * local_height_weight x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold local_height_weight
  rw [log_abs_int_norm_eq x hx, mul_div_cancel₀ _ hd.ne']

theorem height_log_norm_formula_2 (x : 𝓞 F) (hx : x ≠ 0) :
    local_height_weight x = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| / finrank ℚ F := by
  unfold local_height_weight
  rw [log_abs_int_norm_eq x hx]

end height_log_norm_formula

open height_log_norm_formula in
theorem height_function_properties_holds_diophantine_approximation_minkowski_2 : height_log_norm_formula := by
  intro F _ _ x y hx hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlo, hhi⟩ := (bounded_height_framework.F.integral_element_height_axioms_hold F x y).2.2.2.2.2.1 hx
  refine ⟨?_, ?_, ?_, ?_, log_abs_int_norm_eq_finrank_times_height x hx⟩
  · rw [height_log_norm_formula_2 x hx]
    exact div_nonneg hlo hd.le
  · rw [height_log_norm_formula_2 x hx, div_le_iff₀ hd, mul_comm]
    exact hhi
  · rw [height_log_norm_formula_2 x hx, height_log_norm_formula_2 y hy, height_log_norm_formula_2 (x * y) (mul_ne_zero hx hy), ← add_div, map_mul,
      Int.cast_mul, abs_mul, Real.log_mul]
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx))
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hy))
  · intro k
    rw [height_log_norm_formula_2 x hx, height_log_norm_formula_2 (x ^ k) (pow_ne_zero k hx), map_pow, Int.cast_pow, abs_pow, Real.log_pow,
      mul_div_assoc]

end bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.matrix_step_function_data_structure
