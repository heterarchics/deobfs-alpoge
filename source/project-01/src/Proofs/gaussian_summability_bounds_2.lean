import Mathlib
import Proofs.diophantine_lie_approximation
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false

open Matrix

private lemma summable_gaussian_shift {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Summable fun n : ℤ => Real.exp (-Real.pi * c * ((n : ℝ) + a) ^ 2) := by
  refine (summable_pow_mul_jacobiTheta₂_term_bound (c * |a|) hc 0).of_nonneg_of_le
    (fun n => (Real.exp_pos _).le) fun n => ?_
  rw [pow_zero, one_mul, Real.exp_le_exp]
  have h : -(2 * |a| * |(n : ℝ)|) ≤ 2 * (n : ℝ) * a := by
    have := neg_abs_le (2 * (n : ℝ) * a)
    rwa [abs_mul, abs_mul, abs_two, mul_right_comm] at this
  have key : 0 ≤ ((n : ℝ) + a) ^ 2 - (n : ℝ) ^ 2 + 2 * |a| * |(n : ℝ)| := by
    nlinarith [sq_nonneg a]
  have hpc : 0 ≤ Real.pi * c := (mul_pos Real.pi_pos hc).le
  rw [Int.cast_abs]
  nlinarith [mul_nonneg hpc key]

private lemma summable_finite_product : ∀ (g : ℕ) (f : Fin g → ℤ → ℝ), (∀ j n, 0 ≤ f j n) →
    (∀ j, Summable (f j)) → Summable fun n : Fin g → ℤ => ∏ j, f j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, h0, hs => by
    have ih := summable_finite_product g (fun j => f j.succ) (fun _ _ => h0 _ _) fun _ => hs _
    have hp := (hs 0).mul_of_nonneg ih (fun n => h0 0 n)
      fun n => Finset.prod_nonneg fun j _ => h0 _ _
    rw [← (Fin.consEquiv fun _ => ℤ).summable_iff]
    convert hp using 1
    funext x
    simp [Fin.prod_univ_succ]

private lemma gaussian_integral_bound {g : ℕ} {c : ℝ} {τ : matrix_quadratic_form_bounds.valuation_ring_structure g}
    (quadratic_form_nonneg_2 : (τ.map Complex.im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef)
    (v w z : Fin g → ℝ) (u a b : Fin g → ℂ) (hu : u = fun j => (v j : ℂ))
    (ha : a = fun j => (z j : ℂ)) (hb : b = fun j => (w j : ℂ)) :
    ‖matrix_quadratic_form_bounds.ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)‖ ≤
      ∏ j, Real.exp (-Real.pi * c * v j ^ 2) := by
  subst hu ha hb
  have vec_dot_prop : ((fun j => (v j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v j : ℂ)).im =
      v ⬝ᵥ (τ.map Complex.im) *ᵥ v := by
    simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum, mul_comm]
  have finrank_eq_3 : ∀ s t : Fin g → ℝ, ((fun j => (s j : ℂ)) ⬝ᵥ fun j => (t j : ℂ)).im = 0 := by
    intro s t; simp [dotProduct, Complex.im_sum]
  have hpos := quadratic_form_nonneg_2.dotProduct_mulVec_nonneg v
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at hpos
  rw [matrix_quadratic_form_bounds.ex, Complex.norm_exp, ← Real.exp_sum, Real.exp_le_exp]
  have hasFDeriv_re_of_hasDerivAt : ∀ X : ℂ, (2 * (Real.pi : ℂ) * Complex.I * X).re = -(2 * Real.pi * X.im) := by
    intro X; simp [Complex.mul_re, Complex.mul_im]
  have hsum : ∑ j, -Real.pi * c * v j ^ 2 = -Real.pi * (c * v ⬝ᵥ v) := by
    simp [dotProduct, Finset.mul_sum, sq, mul_assoc]
  rw [hasFDeriv_re_of_hasDerivAt, Complex.sub_im, Complex.add_im, Complex.div_ofNat_im, Complex.div_ofNat_im, finrank_eq_3, finrank_eq_3,
    vec_dot_prop, hsum]
  nlinarith [mul_le_mul_of_nonneg_left hpos Real.pi_pos.le]

theorem matrix_quadratic_form_bounds.group_action_height_bounds.quadratic_form_norm_bound : matrix_quadratic_form_bounds.quadratic_form_norm_bound_matrix_quadratic_form_bounds := by
  intro g y c hc
  have hs : Summable fun n : Fin g → ℤ =>
      ∏ j, Real.exp (-Real.pi * c * ((n j : ℝ) + -((y (.inr j) : ℚ) : ℝ)) ^ 2) :=
    summable_finite_product g (fun j m => Real.exp (-Real.pi * c * ((m : ℝ) + -((y (.inr j) : ℚ) : ℝ)) ^ 2))
      (fun _ _ => (Real.exp_pos _).le) fun j => summable_gaussian_shift hc _
  obtain ⟨C, hC⟩ := hs
  refine ⟨C, fun τ _ quadratic_form_nonneg_2 => ?_⟩
  unfold matrix_quadratic_form_bounds.coefficient_true_branch
  refine tsum_of_norm_bounded hC fun n => ?_
  dsimp only
  exact gaussian_integral_bound quadratic_form_nonneg_2 (fun j => (n j : ℝ) + -((y (.inr j) : ℚ) : ℝ)) (fun j => ((y (.inl j) : ℚ) : ℝ))
    (fun j => -((y (.inr j) : ℚ) : ℝ)) _ _ _ (by funext j; push_cast; rfl) (by funext j; push_cast; rfl)
    (by funext j; push_cast; rfl)
