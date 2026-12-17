module

public import Proofs.nonarchimedean_height_roots

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
open Polynomial

namespace power_series_order

variable {L : Type} [Field L]

theorem power_series_order_mul_pow_power_series_order_mul {c y : PowerSeries L} {m : ℕ} (hc : PowerSeries.coeff 0 c ≠ 0) (hy : y.order = m)
    (e : ℕ) : (c * y ^ e).order = ((e * m : ℕ) : ℕ∞) := by
  have hc0 : c.order = 0 := by
    simpa using (PowerSeries.order_eq_nat (φ := c) (n := 0)).2 ⟨hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [PowerSeries.order_mul, PowerSeries.order_pow, hc0, hy, zero_add, nsmul_eq_mul]
  push_cast
  rfl

end power_series_order

open power_series_order in
theorem monic_root_nonzero_constant_nonarchimedean_height_main_2 : power_series_order := by
  intro L _ P y hP hunit bounded_integral_power_and_root hy
  by_contra h0
  set m := y.order.toNat
  have integrality_result_2 : y.order = m := (ENat.natCast_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : y.order = ((0 : ℕ) : ℕ∞) := by rw [integrality_result_2, h]
      exact ((PowerSeries.order_eq_nat.1 this).1) h0
    · exact h
  have hP0 : P ≠ 0 := hP.ne_zero
  set k₀ := P.natTrailingDegree
  have coeff_zero_nonzero : ∀ k ∈ P.support, PowerSeries.coeff 0 (P.coeff k) ≠ 0 := fun k hk h =>
    (mem_support_iff.1 hk) (hunit k h)
  have key : PowerSeries.coeff (k₀ * m) (P.eval y) ≠ 0 := by
    rw [eval_eq_sum, Polynomial.sum_def, map_sum,
      Finset.sum_eq_single_of_mem k₀ (natTrailingDegree_mem_support_of_nonzero hP0)]
    · have := power_series_order_mul_pow_power_series_order_mul (coeff_zero_nonzero k₀ (natTrailingDegree_mem_support_of_nonzero hP0)) integrality_result_2 k₀
      exact (PowerSeries.order_eq_nat.1 this).1
    · intro k hk kernel_nonzero
      have hlt : k₀ < k := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp k hk) (Ne.symm kernel_nonzero)
      apply PowerSeries.coeff_of_lt_order
      rw [power_series_order_mul_pow_power_series_order_mul (coeff_zero_nonzero k hk) integrality_result_2 k]
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hlt hm1
  rw [bounded_integral_power_and_root, map_zero] at key
  exact key rfl

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
