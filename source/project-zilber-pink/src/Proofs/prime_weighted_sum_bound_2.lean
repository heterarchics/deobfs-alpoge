module
public import Proofs.prime_sieve_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Real
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation

theorem prime_weighted_sum_approximation_bound {x x' Z : ℝ} {m : ℕ} {sh : ℕ → ℝ} (h_approx_cond_3 : ∀ p, 0 ≤ sh p ∧ sh p ≤ 1) (hx : 1 ≤ x)
    (P_holds_for_algebra_map : √x ≤ m) (hms : (m : ℝ) < √x + 1) (one_point_weighted_sum_probabilistic_independence_bounds : 1 ≤ Z) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh p * log p *
        (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh p * log p *
        (integrated_cutoff_function ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
          integrated_cutoff_function (x' / p) / x') + 24 * (2 * log Z + 2) / √x := by
  have hs1 : 1 ≤ √x := one_le_sqrt.mpr hx
  have hxx : √x * √x = x := mul_self_sqrt (by linarith)
  have hx0 : 0 < x := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlo : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have h3 : x * (3 / √x) = 3 * √x := by
    rw [show x * (3 / √x) = 3 * (x / √x) by ring, div_sqrt]
  have hhi : (m : ℝ) ^ 2 ≤ x * (1 + 3 / √x) := by
    rw [mul_add, mul_one, h3]
    nlinarith [mul_lt_mul'' hms hms hm0 hm0]
  have homogeneous_component_preserved_under_move := prime_sum_kappa_difference_bound (κ := integrated_cutoff_function)
    (fun y₀ y₁ h₀ h₁ => f_over_y_lipschitz_in_log h₀ h₁) hx0 hlo hhi one_point_weighted_sum_probabilistic_independence_bounds
  rw [prime_sum_iic_eq_ioc, prime_sum_iic_eq_ioc, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) homogeneous_component_preserved_under_move
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  obtain ⟨h_claim_3, h_shift_bound_6⟩ := h_approx_cond_3 p
  set A := integrated_cutoff_function (x / p) / x
  set B := integrated_cutoff_function ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2
  set C := integrated_cutoff_function (x' / p) / x'
  have hT : 0 ≤ log (p : ℝ) * |B - A| := mul_nonneg hl (abs_nonneg _)
  have hy : log (p : ℝ) * (A - B) ≤ log (p : ℝ) * |B - A| := by
    refine mul_le_mul_of_nonneg_left ?_ hl
    rw [abs_sub_comm]
    exact le_abs_self _
  calc sh p * log (p : ℝ) * (A - C) - sh p * log (p : ℝ) * (B - C)
      = sh p * (log (p : ℝ) * (A - B)) := by ring
    _ ≤ sh p * (log (p : ℝ) * |B - A|) := mul_le_mul_of_nonneg_left hy h_claim_3
    _ ≤ 1 * (log (p : ℝ) * |B - A|) := mul_le_mul_of_nonneg_right h_shift_bound_6 hT
    _ = log (p : ℝ) * |B - A| := one_mul _

end additive_combinatorics_sieve.Field.field_galois_approximation
