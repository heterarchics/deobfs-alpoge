module
public import Proofs.height_bound_homogenization

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

theorem height_bound_from_polynomial_root {q : ℚ[X]} {e H : ℕ} (zero_character_bounded_denominator : q ≠ 0) (hq : poly_cleared_bounded q e H)
    (F : Type) [Field F] [NumberField F] (x : F) (hx : aeval x q = 0) : ht x ≤ height_bound_fn e H := by
  have hq' := hq
  obtain ⟨m, hm0, h_log_height_bound_10, -⟩ := hq
  have hH : 1 ≤ H := le_trans hm0 h_log_height_bound_10
  have h1 : poly_cleared_bounded (1 : ℚ[X]) e H := by
    refine ⟨1, Nat.one_pos, hH, ?_, fun i => ?_⟩
    · simp
    · by_cases hi : i = 0
      · exact ⟨1, by exact_mod_cast hH, by simp [hi]⟩
      · exact ⟨0, by simp, by simp [hi, Polynomial.coeff_one]⟩
  have h := ht_ratio_main_bound (p := q) (q := 1) isCoprime_one_right hq' h1 F x
  have h_res_eq_zero : q.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at hx
    exact zero_character_bounded_denominator (by rw [eq_C_of_natDegree_eq_zero h0, (map_eq_zero_iff _ (algebraMap ℚ F).injective).1 hx,
      C_0])
  have h_approx_bound_12 : 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h0 : ht (0 : F) = 0 := by simp [ht, Height.logHeight₁_zero]
  simp only [hx, map_one, div_one, h0, natDegree_one, Nat.zero_le, max_eq_left, zero_sub, abs_neg] at h
  calc ht x ≤ q.natDegree * ht x :=
        le_mul_of_one_le_left h_approx_bound_12 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h_res_eq_zero)
    _ ≤ |q.natDegree * ht x| := le_abs_self _
    _ ≤ height_bound_fn e H := h

end valuation_height_bounds_4
