module
public import Proofs.density_bound_content_one

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open Finset

private lemma nonempty_mv_poly_family {n s : ℕ}
    {G : Fin s → MvPolynomial (Fin n) ℤ} (hG : content_one_polynomials G) : ∃ j, G j ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have h0 : IsUnit (0 : MvPolynomial (Fin n) ℚ) := hG 0 fun i => by simp [h i]
  exact not_isUnit_zero h0

private lemma density_bound_content_one_at_zero : density_bound_content_one 0 := by
  intro s G hG η _
  obtain ⟨j, hj⟩ := nonempty_mv_poly_family hG
  set c : ℤ := (G j).coeff 0 with hc
  have hc0 : c ≠ 0 := by
    intro h
    apply hj
    rw [MvPolynomial.eq_C_of_isEmpty (G j), ← hc, h, map_zero]
  have heval : ∀ x : Fin 0 → ℤ, MvPolynomial.eval x (G j) = c := by
    intro x
    rw [MvPolynomial.eq_C_of_isEmpty (G j), MvPolynomial.eval_C]
  refine ⟨(c.natAbs : ℝ) + 1, fun z hz => ⟨0, fun X _ a b _ => ?_⟩⟩
  have norm_nonneg_z : (0 : ℝ) < z := by exact_mod_cast hz
  have hcard0 : (0 : ℝ) ≤ #(Icc a b) := Nat.cast_nonneg _
  by_cases h_factorization_7 : count_large_prime_divisors G z a b = 0
  · rw [h_factorization_7, Nat.cast_zero]
    positivity
  · classical
    have kernel_nonzero : (filter (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧
        ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)) (Icc a b)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      apply h_factorization_7
      unfold count_large_prime_divisors
      convert congrArg Finset.card h
      simp
    obtain ⟨x, hx⟩ := kernel_nonzero
    obtain ⟨_, p, _, h_z_pow_eq, hdvd⟩ := Finset.mem_filter.1 hx
    have hpc : (p : ℤ) ∣ c := heval x ▸ hdvd j
    have h_val_le_one_3 : p ≤ c.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.2 hc0) (Int.natCast_dvd.1 hpc)
    have coeff_complex_height_bound : (z : ℝ) ≤ c.natAbs := by exact_mod_cast (h_z_pow_eq.trans_le h_val_le_one_3).le
    have h_ratio_in_oval : 1 ≤ ((c.natAbs : ℝ) + 1) / z := by
      rw [le_div_iff₀ norm_nonneg_z]
      linarith
    have hle : (count_large_prime_divisors G z a b : ℝ) ≤ #(Icc a b) := by
      unfold count_large_prime_divisors
      exact_mod_cast Finset.card_filter_le _ _
    calc (count_large_prime_divisors G z a b : ℝ) ≤ #(Icc a b) := hle
      _ = 1 * #(Icc a b) := (one_mul _).symm
      _ ≤ ((c.natAbs : ℝ) + 1) / z * #(Icc a b) :=
        mul_le_mul_of_nonneg_right h_ratio_in_oval hcard0

theorem induction_implies_all_dimensions : induction_implies_all := by
  intro reduce_polynomial_identity_to_S n
  induction n with
  | zero => exact density_bound_content_one_at_zero
  | succ n ih => exact reduce_polynomial_identity_to_S n ih

end valuation_height_bounds_4
