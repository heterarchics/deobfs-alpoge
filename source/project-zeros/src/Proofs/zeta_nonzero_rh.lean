module

public import Mathlib.NumberTheory.LSeries.Nonvanishing

@[expose] public section

namespace additive_combinatorics_sieve.dirichlet_l_function_rh

theorem euler_factor_nonzero_dirichlet_l_function_rh {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  have hn : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s).re :=
    Complex.norm_natCast_cpow_of_pos hp.pos (-s)
  have hlt : (p : ℝ) ^ (-s).re < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · exact_mod_cast hp.one_lt
    · simp only [Complex.neg_re]; linarith
  rw [h1, norm_one] at hn
  linarith

theorem finite_euler_product_nonzero (N : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact euler_factor_nonzero_dirichlet_l_function_rh (Nat.prime_of_mem_primeFactors hp) hs

theorem not_negative_even_integer {s : ℂ} (hs : 0 < s.re) : ¬∃ n : ℕ, s = -2 * (n + 1) := by
  rintro ⟨n, rfl⟩
  have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
  rw [this] at hs
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

theorem zeta_nonzero_rh (h_poly_identity : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re)
    (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  rcases le_or_gt 1 s.re with h | h
  · exact riemannZeta_ne_zero_of_one_le_re h
  · intro hz
    have := h_poly_identity s hz (not_negative_even_integer (by linarith)) hs1
    linarith

theorem dirichlet_l_nonzero_rh (h_poly_identity : RiemannHypothesis) (N : ℕ) [NeZero N] {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : (1 : DirichletCharacter ℂ N).LFunction s ≠ 0 := by
  have hL := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hs1
  rw [DirichletCharacter.LFunctionTrivChar] at hL
  rw [hL]
  exact mul_ne_zero (finite_euler_product_nonzero N (by linarith))
    (zeta_nonzero_rh h_poly_identity hs hs1)

theorem dirichlet_l_zero_implies_critical_line (h_poly_identity : RiemannHypothesis) (N : ℕ) [NeZero N] {s : ℂ}
    (h0 : 0 < s.re) (h1 : s.re < 1) (hz : (1 : DirichletCharacter ℂ N).LFunction s = 0) :
    s.re = 1 / 2 := by
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at h1
  have hL := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hs1
  rw [DirichletCharacter.LFunctionTrivChar] at hL
  rw [hL] at hz
  have hζ : riemannZeta s = 0 :=
    (mul_eq_zero.mp hz).resolve_left (finite_euler_product_nonzero N h0)
  exact h_poly_identity s hζ (not_negative_even_integer h0) hs1

end additive_combinatorics_sieve.dirichlet_l_function_rh
