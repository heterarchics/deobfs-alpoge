module
public import Proofs.resultant_bezout_bounds

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial

namespace bounded_discriminant_bezout

private lemma coeff_bound_scaled_by_r {f : ℤ[X]} {r H : ℕ} (hr : 1 ≤ r) (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) (i : ℕ) :
    |f.coeff i| ≤ ((r * H : ℕ) : ℤ) :=
  (hH i).trans (by exact_mod_cast Nat.le_mul_of_pos_left H hr)

private lemma derivative_coeff_bound_derivative_coefficient_bounds {f : ℤ[X]} {H : ℕ} (hH : ∀ i, |f.coeff i| ≤ (H : ℤ)) (i : ℕ) :
    |(derivative f).coeff i| ≤ ((f.natDegree * H : ℕ) : ℤ) := by
  rw [coeff_derivative]
  by_cases hi : f.natDegree < i + 1
  · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul, abs_zero]
    positivity
  · rw [not_lt] at hi
    have h1 : |((i : ℤ) + 1)| = ((i + 1 : ℕ) : ℤ) := by
      rw [abs_of_nonneg (by positivity)]
      push_cast
      ring
    have h2 : ((i + 1 : ℕ) : ℤ) ≤ (f.natDegree : ℤ) := by exact_mod_cast hi
    calc |f.coeff (i + 1) * ((i : ℤ) + 1)| = |f.coeff (i + 1)| * ((i + 1 : ℕ) : ℤ) := by
          rw [abs_mul, h1]
      _ ≤ (H : ℤ) * (f.natDegree : ℤ) :=
          mul_le_mul (hH _) h2 (by positivity) (by positivity)
      _ = ((f.natDegree * H : ℕ) : ℤ) := by push_cast; ring

private lemma factorial_power_upper_bound_nat (r H : ℕ) :
    (r + (r - 1)).factorial * (r * H) ^ (r + (r - 1)) ≤ factorial_power_bound_computable_height_bound_parameters r H := by
  unfold factorial_power_bound_computable_height_bound_parameters
  have hle : r + (r - 1) ≤ 2 * r := by omega
  refine Nat.mul_le_mul (Nat.factorial_le hle) ?_
  calc (r * H) ^ (r + (r - 1)) ≤ (r * H + 1) ^ (r + (r - 1)) := Nat.pow_le_pow_left (Nat.le_succ _) _
    _ ≤ (r * H + 1) ^ (2 * r) := Nat.pow_le_pow_right (Nat.succ_pos _) hle

end bounded_discriminant_bezout

open bounded_discriminant_bezout in
theorem bounded_discriminant_bezout_from_resultant (hB : resultant_bezout_property) (hA : sylvester_coefficient_bound) : bounded_discriminant_bezout := by
  intro f hsep hr H hH
  obtain ⟨kernel_nonzero, u, w, huw⟩ := hB f hsep hr
  refine ⟨u, w, _, kernel_nonzero, ?_, huw⟩
  have hD := hA f (derivative f) f.natDegree (f.natDegree - 1) (f.natDegree * H) le_rfl
    (natDegree_derivative_le f) (coeff_bound_scaled_by_r hr hH) (derivative_coeff_bound_derivative_coefficient_bounds hH)
  exact hD.trans (by exact_mod_cast factorial_power_upper_bound_nat f.natDegree H)

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
