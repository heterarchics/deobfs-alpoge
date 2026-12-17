import Proofs.affine_substitution_degree

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
open MvPolynomial Metric

theorem homogeneous_eval_scalar_mul {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ} (h : P.IsHomogeneous k) (c : ℂ) (u : ι → ℂ) :
    eval (c • u) P = c ^ k * eval u P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = k := by
    rw [← h (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem vanishing_val_implies_zero {e j : ℕ} {Φ : MvPolynomial (Fin (e + 1)) ℂ} (h : Φ.IsHomogeneous j) (z : ∀ τ, eval (Fin.cons 1 τ) Φ = 0) : Φ = 0 := by
  refine (mul_eq_zero.1 (MvPolynomial.funext (p := X 0 * Φ) (q := 0) fun x => ?_)).resolve_left (X_ne_zero 0)
  rw [map_mul, eval_X, map_zero]
  rcases eq_or_ne (x 0) 0 with a | a
  · rw [a, zero_mul]
  have : x = x 0 • (Fin.cons 1 fun i => x i.succ / x 0 : Fin (e + 1) → ℂ) :=
    _root_.funext (Fin.cases (mul_one _).symm fun i => (mul_div_cancel₀ _ a).symm)
  rw [(congrArg (eval · Φ) this).trans (homogeneous_eval_scalar_mul h _ _), z, mul_zero, mul_zero]

theorem vanishing_with_analytic_bound_implies_zero (to_onnf_abbrev : perturbed_evaluation_nonvanishing) (m : ℕ) : ∃ c : ℕ, ∀ (e j Q : ℕ) (W : ℝ) (Ψ : (Fin m → ℂ) → Fin e → ℂ) (Φ : MvPolynomial (Fin (e + 1)) ℂ),
    1 ≤ W → DifferentiableOn ℂ Ψ (ball 0 W⁻¹) → (∀ z ∈ ball (0 : Fin m → ℂ) W⁻¹, ‖Ψ z‖ ≤ 3) →
    (∀ τ, ∃ c, fderiv ℂ Ψ 0 c = τ ∧ ‖c‖ ≤ W * ‖τ‖) → Φ.IsHomogeneous j → 12 * W ^ 3 * (j + 1) ^ 2 * Real.exp ((j + 2) ^ c) ≤ Q →
    (∀ ν : Fin m → ℕ, (fun l => (ν l : ℂ) / Q) ∈ ball (0 : Fin m → ℂ) W⁻¹ → eval (Fin.cons 1 (Ψ fun l => (ν l : ℂ) / Q)) Φ = 0) →
      Φ = 0 := by
  obtain ⟨c, to_onnf_abbrev⟩ := to_onnf_abbrev m
  refine ⟨c, fun e j Q W Ψ Φ ax_schining_main d b r h hQ z => vanishing_val_implies_zero h fun τ => ?_⟩
  have vanishing_propagation : 0 < W := one_pos.trans_le ax_schining_main
  have Q_nonneg_diagonal : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQ
  have bad_prime_condition : (Q : ℂ) ≠ 0 := by exact_mod_cast Q_nonneg_diagonal.ne'
  choose ρ r1 r2 using r
  have ev : ∀ w : Fin m → ℂ, eval ((Q : ℂ) • w) (affine_substitution (Fin.cons 1 (Ψ 0)) (fun l => (Q : ℂ)⁻¹ • Fin.cons 0 (fderiv ℂ Ψ 0 (Pi.single l 1))) Φ) =
      eval (Fin.cons 1 (Ψ 0 + fderiv ℂ Ψ 0 w)) Φ := fun w => by
    rw [affine_substitution_eval_identity]
    refine congrArg (eval · Φ) (_root_.funext (Fin.cases (by simp [Finset.sum_apply]) fun i => ?_))
    have e1 : ∀ l, ((Q : ℂ) • w) l * (Q : ℂ)⁻¹ = w l := fun l => by
      rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, mul_inv_cancel₀ bad_prime_condition, one_mul]
    have e2 : fderiv ℂ Ψ 0 w = ∑ l, w l • fderiv ℂ Ψ 0 (Pi.single l 1) := by
      rw [(congrArg (fderiv ℂ Ψ 0) (pi_eq_sum_univ' w)).trans (map_sum _ _ _)]
      exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
    simp only [smul_smul, e1]
    simp only [e2, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.cons_succ]
  have nz : ∀ ν : Fin m → Fin (j + 1), ‖fun l => ((ν l : ℕ) : ℂ) / Q‖ ≤ j / Q := fun ν =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.lt_succ_iff.1 (ν l).2)) Q_nonneg_diagonal.le
  have A_succ2_E1 : 1 ≤ Real.exp ((j + 2) ^ c) := Real.one_le_exp (by positivity)
  have ring_int_embedding : (0 : ℝ) ≤ j := j.cast_nonneg
  have mem : ∀ ν : Fin m → Fin (j + 1), (fun l => ((ν l : ℕ) : ℂ) / Q) ∈ ball (0 : Fin m → ℂ) W⁻¹ := fun ν =>
    mem_ball_zero_iff.2 ((nz ν).trans_lt (by
      rw [div_lt_iff₀ Q_nonneg_diagonal, inv_mul_eq_div, lt_div_iff₀ vanishing_propagation]
      refine lt_of_lt_of_le ?_ ((le_mul_of_one_le_right (by positivity) A_succ2_E1).trans hQ)
      have a1 : W ≤ 12 * W ^ 3 := by linarith [le_self_pow₀ ax_schining_main three_ne_zero]
      have a2 : (j : ℝ) < (j + 1) ^ 2 := by linarith [sq_nonneg (j : ℝ)]
      rw [mul_comm]
      exact mul_lt_mul' a1 a2 ring_int_embedding (by positivity)))
  have P0 := to_onnf_abbrev j (fun ν => (Q : ℂ) • ((fun l => ((ν l : ℕ) : ℂ) / Q) +
    ρ (Ψ (fun l => ((ν l : ℕ) : ℂ) / Q) - Ψ 0 - fderiv ℂ Ψ 0 fun l => ((ν l : ℕ) : ℂ) / Q))) _ (fun ν i => ?_)
      ((affine_substitution_degree_bound _ _ Φ).trans h.totalDegree_le) fun ν => (ev _).trans (by
        rw [map_add, r1, add_sub_cancel, add_sub_cancel]; exact z _ (mem ν))
  · have := ev (ρ (τ - Ψ 0))
    rw [P0, map_zero, r1, add_sub_cancel] at this
    exact this.symm
  have s := taylor_remainder_bound_analytic_polynomial_approximation (inv_pos.2 vanishing_propagation) d b (mem ν)
  rw [sub_zero, div_inv_eq_mul] at s
  have s2 := ((norm_le_pi_norm _ i).trans (r2 _)).trans (mul_le_mul_of_nonneg_left (s.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (nz ν) vanishing_propagation.le) 2) (by norm_num))) vanishing_propagation.le)
  rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, mul_div_cancel₀ _ bad_prime_condition, add_sub_cancel_left, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left s2 Q_nonneg_diagonal.le).trans ?_
  rw [show Q * (W * (4 * 3 * (j / Q * W) ^ 2)) = 12 * W ^ 3 * j ^ 2 / Q by field_simp <;> ring, Real.exp_neg, div_le_iff₀ Q_nonneg_diagonal,
    inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ring_int_embedding (by linarith) 2) (by positivity))
    (Real.exp_pos _).le) hQ

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
