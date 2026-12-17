module
public import Proofs.height_bound_exponential
import Proofs.squarefree_value_density_4

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

open Polynomial

namespace coefficient_logarithmic_bounds

theorem bound_ge_one {f : ℤ[X]} (hf : f ≠ 0) {H : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) :
    (1 : ℝ) ≤ H := by
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have h1 : (1 : ℤ) ≤ |f.leadingCoeff| := Int.one_le_abs hlc
  have h2 : (1 : ℤ) ≤ (H : ℤ) := h1.trans (hH f.natDegree)
  exact_mod_cast h2

theorem log_coeff_bound_coefficient_logarithmic_bounds {c : ℤ} {H : ℕ} (one_le_h : (1 : ℝ) ≤ H) (hc : |c| ≤ (H : ℤ)) :
    Real.log (max 1 |(c : ℝ)|) ≤ Real.log H := by
  have hcR : |(c : ℝ)| ≤ (H : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast hc
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le one_le_h hcR)

end coefficient_logarithmic_bounds

open coefficient_logarithmic_bounds in
theorem height_bound_conjecture_computable_height_bound_parameters_3 : coefficient_logarithmic_bounds := by
  intro T hT f hsep hd H n hH a b hab kernel_nonzero
  set d := f.natDegree
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    simp [d] at hd
  have one_le_h := bound_ge_one rational_in_zmultiples_implies_zero hH
  have hδ : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hA : (0 : ℝ) ≤ (T (d + 1) n : ℝ) := Nat.cast_nonneg _
  have hF := hT (d + 1) n (by omega)
  have key := bounded_height_framework.squarefree_value_density_3.lower_bound_on_divisor_size (n := d) hd hδ hA hF rfl hsep
    (B := Real.log H) (fun i => log_coeff_bound_coefficient_logarithmic_bounds one_le_h (hH i)) hab kernel_nonzero
  set x : ℝ := ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * (T (d + 1) n : ℝ) * (1 + Real.log H)
  have h2 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1))
      = Real.exp x * (Real.exp (-x) * max |(a : ℝ)| |(b : ℝ)| ^ ((d : ℝ) - 1 - 1 / ((n : ℝ) + 1))) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ Real.exp x * (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (b * valuation_height_bounds_4.homogenized_polynomial_value f a b).natAbs : ℝ) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
