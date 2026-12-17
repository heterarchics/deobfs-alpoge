module
public import Proofs.squarefree_bezout_resultant

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Finset

private theorem nonempty_mv_poly_family {n s : ℕ}
    {G : Fin s → MvPolynomial (Fin n) ℤ} (hG : content_one_polynomials G) : ∃ i, G i ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact not_isUnit_zero (hG 0 fun i => by simp [h i])

private theorem eval_zero_vars_is_constant_coeff (P : MvPolynomial (Fin 0) ℤ) (x : Fin 0 → ℤ) :
    MvPolynomial.eval x P = P.coeff 0 := by
  conv_lhs => rw [P.as_sum]
  rw [MvPolynomial.eval_sum]
  have hsub : P.support ⊆ {0} := fun m _ => by
    simp [Subsingleton.elim m 0]
  rw [Finset.sum_subset hsub (fun m _ hm => by simp_all)]
  simp

private theorem zero_vars_constant_zero_implies_zero (P : MvPolynomial (Fin 0) ℤ)
    (h : P.coeff 0 = 0) : P = 0 := by
  ext m
  simp [Subsingleton.elim m 0, h]

private theorem interval_in_zero_vars_has_one_element (lo hi : Fin 0 → ℤ) : #(Icc lo hi) = 1 := by
  simp [Pi.card_Icc]

private theorem counting_bound_in_zero_vars {s : ℕ}
    {G : Fin s → MvPolynomial (Fin 0) ℤ} {e H : ℕ} (hG : content_one_polynomials G)
    (hsize : ∀ i, bounded_multivariate_polynomial_local_density_root_counting e H (G i)) {z : ℕ} {lo hi : Fin 0 → ℤ}
    (hc : count_large_prime_divisors G z lo hi ≠ 0) : z < H := by
  classical
  obtain ⟨i, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := nonempty_mv_poly_family hG
  unfold count_large_prime_divisors at hc
  obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp hc
  obtain ⟨-, p, hp, h_z_pow_eq, hdvd⟩ := Finset.mem_filter.mp hx
  have hc0 : (G i).coeff 0 ≠ 0 := fun h => kernel_preservation_bounded_height_polynomials_and_eigenform_exi (zero_vars_constant_zero_implies_zero _ h)
  have hpc : (p : ℤ) ∣ (G i).coeff 0 := by simpa [eval_zero_vars_is_constant_coeff] using hdvd i
  have hle : p ≤ ((G i).coeff 0).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) (Int.natCast_dvd.mp hpc)
  have hH : ((G i).coeff 0).natAbs ≤ H := by
    have := (hsize i).2 0
    rw [Int.abs_eq_natAbs] at this
    omega
  omega

theorem zero_count_base_case_proof : zero_count_base_case := by
  intro s G e H hG hsize a z hz X _ lo hi _
  have hB : #(Icc lo hi) = 1 := interval_in_zero_vars_has_one_element lo hi
  have hzpos : (0 : ℝ) < z := by exact_mod_cast hz
  have hconst : recursive_sum_bound 0 s e H a = H := rfl
  rw [hB, hconst]
  have hle : count_large_prime_divisors G z lo hi ≤ 1 := by
    classical
    calc count_large_prime_divisors G z lo hi ≤ #(Icc lo hi) := by
          unfold count_large_prime_divisors
          convert Finset.card_filter_le _ _
      _ = 1 := hB
  rcases Nat.eq_zero_or_pos (count_large_prime_divisors G z lo hi) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, Nat.cast_one, mul_one]
    positivity
  · have h_mem_12 : z < H := counting_bound_in_zero_vars hG hsize hpos.ne'
    have h1 : (count_large_prime_divisors G z lo hi : ℝ) ≤ 1 := by exact_mod_cast hle
    have h2 : (1 : ℝ) ≤ (H : ℝ) / z := by
      rw [le_div_iff₀ hzpos, one_mul]
      exact_mod_cast h_mem_12.le
    simpa using h1.trans h2

end valuation_height_bounds_4.residue_field_derivations
