import Proofs.homogeneous_poly_vanishing_4
import Proofs.analytic_polynomial_approximation_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
open Matrix MvPolynomial Metric
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem polynomial_vanishing_implies_zero_analytic_polynomial_approximation (to_onnf_abbrev : perturbed_evaluation_nonvanishing) (k₀ : ℕ) : ∃ c : ℕ, ∀ (κ : Type) (θ : vec_2 D.n ℝ → κ → ℂ) V y e (X W : ℝ) (Y : ℕ), 2 ≤ X → Y ≤ X → 1 ≤ W →
    W ≤ Real.exp X → analytic_with_poly_derivatives θ V y e W Y → ∃ I : Fin (e + 1) → κ, ∀ (j : ℕ) (Φ : MvPolynomial (Fin (e + 1)) ℂ), Φ.IsHomogeneous j →
      (∀ α (N : ℕ), integral_matrix_structure D N α → ((k₀ * N : ℕ) : ℝ) ≤ Real.exp ((X + j) ^ c) → map_to_real_x α *ᵥ y - y ∈ real_span_lie V →
        eval (θ (map_to_real_x α *ᵥ y) ∘ I) Φ = 0) → Φ = 0 := by
  choose c₀ h0 using vanishing_with_analytic_bound_implies_zero to_onnf_abbrev
  obtain ⟨c₁, h1⟩ := Finite.exists_le fun m : Fin (D.n + 1) => c₀ m
  obtain ⟨c, hc⟩ := real_polynomial_big_O_power (Polynomial.C (k₀ : ℝ) + Polynomial.C (D.n : ℝ) *
    (2 * (Polynomial.X * (12 + 3 * Polynomial.X + 2 * Polynomial.X + Polynomial.X ^ c₁ + 1) + Polynomial.X)))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one] at hc
  refine ⟨c, fun κ θ V y e X W Y span_of_pair h_proper_analytic_action_2 ax_schining_main h_ideal_coeff ⟨m, I, Ψ, basis_product, d, b, r, p⟩ => ⟨I, fun j Φ hΦ z => ?_⟩⟩
  have ring_int_embedding : (0 : ℝ) ≤ j := j.cast_nonneg
  have eval_ring_hom_transcendence_valuation_bounds_3 : (j : ℝ) + 2 ≤ X + j := by linarith
  replace h_proper_analytic_action_2 : Y ≤ X + j := by linarith
  replace h_ideal_coeff : W ≤ Real.exp (X + j) := h_ideal_coeff.trans (Real.exp_le_exp.2 (by linarith))
  replace hc := hc (X + j) (by linarith)
  generalize X + j = Z at eval_ring_hom_transcendence_valuation_bounds_3 h_proper_analytic_action_2 h_ideal_coeff hc z
  have edge_valuation_dichotomy : 0 ≤ Z := by linarith
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have l1 : 12 * W ^ 3 * (j + 1) ^ 2 * Real.exp ((j + 2) ^ c₀ m) ≤ Real.exp (12 + 3 * Z + 2 * Z + Z ^ c₁) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    refine mul_le_mul (mul_le_mul (mul_le_mul (ex 12) ((pow_le_pow_left₀ (by linarith) h_ideal_coeff 3).trans_eq (Real.exp_nat_mul Z 3).symm)
      (by positivity) (by positivity)) ((pow_le_pow_left₀ (by positivity) (le_trans (by linarith) (ex Z)) 2).trans_eq
        (Real.exp_nat_mul Z 2).symm) (by positivity) (by positivity)) (Real.exp_le_exp.2 ((pow_le_pow_left₀ (by positivity) eval_ring_hom_transcendence_valuation_bounds_3 _).trans
          (pow_le_pow_right₀ (by linarith) (h1 ⟨m, Nat.lt_succ_of_le basis_product⟩)))) (by positivity) (by positivity)
  have u0 : 0 ≤ 12 + 3 * Z + 2 * Z + Z ^ c₁ := by positivity
  generalize 12 + 3 * Z + 2 * Z + Z ^ c₁ = u at l1 u0 hc
  have choice_q_H_pi_bound : (⌈Real.exp u⌉₊ : ℝ) ≤ Real.exp (u + 1) := by
    have a1 := Nat.ceil_lt_add_one (Real.exp_pos u).le
    have a2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos u).le
    rw [Real.exp_add]
    linarith [Real.one_le_exp u0]
  refine h0 m e j ⌈Real.exp u⌉₊ W Ψ Φ ax_schining_main d b r hΦ (l1.trans (Nat.le_ceil _)) fun ν hν => ?_
  obtain ⟨α, N, n1, shift_two, degree_triple, s, -, square_cubic_bound⟩ := p ν _ (Nat.ceil_pos.2 (Real.exp_pos u)) hν
  rw [square_cubic_bound, homogeneous_eval_scalar_mul hΦ, z α N shift_two (le_trans ?_ (Real.exp_le_exp.2 hc)) degree_triple, mul_zero]
  have m_divisible_by_three : (⌈Real.exp u⌉₊ : ℝ) ^ Y * W ≤ Real.exp (Z * (u + 1) + Z) := by
    rw [Real.exp_add]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) choice_q_H_pi_bound Y).trans ((Real.exp_nat_mul _ Y).symm.trans_le (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right h_proper_analytic_action_2 (by positivity))))) h_ideal_coeff (by linarith) (by positivity)
  rw [Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (ex _) (n1.trans (pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) m_divisible_by_three 2).trans_eq
    (Real.exp_nat_mul _ 2).symm) _)) (by positivity) (by positivity)

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
