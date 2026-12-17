module

public import Proofs.prime_sum_analytic_cont
public import Proofs.frobenius_dirichlet_character
public import Proofs.dirichlet_char_sum
public import Proofs.prime_lseries_dirichlet

@[expose] public section

namespace additive_combinatorics_sieve.dirichlet_l_function_rh

open NumberField

theorem dirichlet_l_series_analytic_continuation (hB : galois_chebotarev_hypothesis) {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      G w = ∑' p : Nat.Primes, (χ (p : ℕ) * (Real.log p : ℂ)) * (p : ℂ) ^ (-w) := by
  obtain ⟨G, hG, h_deriv_eq⟩ := analytic_continuation_prime_sum (CyclotomicField N ℚ)
    (hB (CyclotomicField N ℚ)) (rep_character_value N χ)
  set f₁ : ℕ → ℂ := fun n =>
    (∑ c, rep_character_value N χ c * (arith_frob_density (CyclotomicField N ℚ) c n : ℂ)) * (Real.log n : ℂ)
    with hf₁
  set f₂ : ℕ → ℂ := fun n => χ n * (Real.log n : ℂ) with hf₂
  set g : ℕ → ℂ := fun n => f₁ n - f₂ n with hg
  set D : ℤ := discr (CyclotomicField N ℚ) with hD
  have discriminant_pos : 0 < D.natAbs := Int.natAbs_pos.mpr (discr_ne_zero _)
  have h_pos_n : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set S : Finset ℕ := Finset.range (N + D.natAbs + 1) with hS
  have h_homogeneous_in_set : ∀ n ∉ S, n.Prime → g n = 0 := by
    intro n hn hp
    have hlt : N + D.natAbs + 1 ≤ n := by simpa [hS] using hn
    have h_prime_contains : ¬ n ∣ N := fun h => by have := Nat.le_of_dvd h_pos_n h; omega
    have h_dvd_discr : ¬ (n : ℤ) ∣ D := fun h => by
      have := Nat.le_of_dvd discriminant_pos (Int.natCast_dvd.mp h); omega
    simp only [hg, hf₁, hf₂]
    rw [dirichlet_character_frobenius_sum N χ hp h_prime_contains h_dvd_discr, sub_self]
  have hdiff := LSeries_differentiable_finite_support h_homogeneous_in_set
  refine ⟨fun w => G w - LSeries (additive_combinatorics_sieve.prime_indicator_function g) w, hG.sub hdiff.differentiableOn, ?_⟩
  intro w hw
  have log_absnorm_sum : LSeriesSummable (additive_combinatorics_sieve.prime_indicator_function f₂) w := by
    have h := additive_combinatorics_sieve.log_mul_LSeries_summable (g := fun n => χ n) (C := 1)
      (fun n _ => DirichletCharacter.norm_le_one χ n) hw
    convert h using 1
    funext n
    simp only [LSeries.logMul, additive_combinatorics_sieve.prime_indicator_function, hf₂]
    split_ifs
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
      ring
    · simp
  have h_height_sum : LSeriesSummable (additive_combinatorics_sieve.prime_indicator_function g) w := by
    refine summable_of_ne_finset_zero (s := S) fun n hn => ?_
    simp [LSeries.term, additive_combinatorics_sieve.coeff_zero_outside_finset h_homogeneous_in_set hn]
  have hsplit : additive_combinatorics_sieve.prime_indicator_function f₁ = additive_combinatorics_sieve.prime_indicator_function f₂ + additive_combinatorics_sieve.prime_indicator_function g := by
    funext n
    simp only [additive_combinatorics_sieve.prime_indicator_function, Pi.add_apply, hg]
    split_ifs <;> ring
  have h₁ := additive_combinatorics_sieve.tsum_primes_eq_lseries f₁ w
  have h₂ := additive_combinatorics_sieve.tsum_primes_eq_lseries f₂ w
  simp only [hf₁] at h₁
  simp only [hf₂] at h₂
  show G w - LSeries (additive_combinatorics_sieve.prime_indicator_function g) w = _
  rw [h_deriv_eq w hw, dirichlet_char_sum_vanishes hχ, zero_div, zero_div, sub_zero, h₁, h₂, hsplit,
    LSeries_add log_absnorm_sum h_height_sum]
  ring

end additive_combinatorics_sieve.dirichlet_l_function_rh
