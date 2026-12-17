import Proofs.theta_weighted_homogeneity

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K ring_automorphism_lifting.K.irreducible_triple_structure MvPolynomial Matrix

theorem deriv_eval_mvPoly_zero {σ : Type} [Fintype σ] {x : ℝ → σ → ℂ} {x' : σ → ℂ} {t : ℝ}
    (hx : ∀ v, HasDerivAt (fun s => x s v) (x' v) t) (Q : MvPolynomial σ ℂ) :
    HasDerivAt (fun s => eval (x s) Q) (∑ v, eval (x t) (pderiv v Q) * x' v) t := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t c
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p v hp =>
    simp only [map_mul, eval_X]
    convert hp.fun_mul (hx v) using 1
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul]
    rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu.symm]) (by simp), add_comm]
    simp only [Pi.single_eq_same, map_one, mul_one]
    exact congrArg (· + _) (Finset.sum_congr rfl fun u _ => by ring)

theorem homogeneous_eval_scaling_group_action_height_bounds {σ : Type} {k : ℕ} {Q : MvPolynomial σ ℂ} (hQ : Q.IsHomogeneous k) (c : ℂ)
    (x : σ → ℂ) : eval (c • x) Q = c ^ k * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ v ∈ d.support, d v = k := by simpa [Finsupp.weight_apply, Finsupp.sum] using hQ (mem_support_iff.1 hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem theta_series_derivative_at_zero (h : pure_shimura_bounds_composite_structure Ω) (a : V ν) (i : ν) :
    HasDerivAt (fun s : ℂ => ∑' l : ν → ℤ, ex ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) +
      (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ cast_to_complex a.2 + 2 * ((l i : ℂ) + a.1 i) * s))
      (2 * Real.pi * Complex.I * cons_vector Ω a (some i)) 0 := by
  obtain ⟨c, c₀, hc⟩ := posdef_lower_bound_complex_exponential_fundamentals h.2
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun s => ex (cast_to_complex a.1 ⬝ᵥ affine_transform Ω a + 2 * a.1 i * s))
    (complex_exp_differentiable_complex_exponential_fundamentals.continuous.comp (by fun_prop)).continuousOn
  set f : (ν → ℤ) → ℂ → ℂ := fun l s => ex ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) +
      (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ cast_to_complex a.2 + 2 * ((l i : ℂ) + a.1 i) * s) with hf
  have d : ∀ l s, HasDerivAt (f l) (Real.pi * Complex.I * (2 * ((l i : ℂ) + a.1 i) * 1) * f l s) s := fun l s =>
    periodic_function_fourier.has_deriv_at_exp_composite (((hasDerivAt_id s).const_mul _).const_add _)
  have hu := (summable_gaussian_decay (n := ν)).mul_left
    (B * Real.exp (Real.pi * ((2 * (‖affine_transform Ω a‖ + 1) + 1) ^ 2 / (4 * (c / 2)))))
  have bound : ∀ l, ∀ s ∈ Metric.ball (0 : ℂ) 1, ‖f l s‖ ≤ B * Real.exp (Real.pi *
      ((2 * (‖affine_transform Ω a‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) * Real.exp (-∑ i, |(l i : ℝ)|) := fun l s hs => by
    have e : f l s = ex (cast_to_complex a.1 ⬝ᵥ affine_transform Ω a + 2 * a.1 i * s) *
        ex ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • (affine_transform Ω a + Pi.single i s))) := by
      rw [hf, ← exp_addition_formula]
      simp only [algebraic_identity_mh h.1 a fun i => l i, two_smul, dotProduct_add, dotProduct_single]
      congr 1
      ring
    have hs' := hB s (Metric.ball_subset_closedBall hs)
    rw [e, norm_mul, mul_assoc B]
    refine mul_le_mul hs' (gaussian_quadratic_form_bound (Y := Ω.map Complex.im) (by positivity) (fun y => ?_) (fun u v => ?_)
      (fun u => ?_) l) (norm_nonneg _) ((norm_nonneg _).trans hs')
    · rw [show 2 * (c / 2) = c by ring]
      exact hc y
    · simpa using (half_pos c₀).le
    · refine (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm _ u).trans ((norm_add_le _ _).trans ?_))
      rw [Pi.norm_single]
      exact add_le_add_right (mem_ball_zero_iff.1 hs).le _
  have d' : ∀ l, DifferentiableOn ℂ (f l) (Metric.ball 0 1) := fun l s _ =>
    (d l s).differentiableAt.differentiableWithinAt
  have m : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  convert ((Complex.differentiableOn_tsum_of_summable_norm hu d' Metric.isOpen_ball bound).differentiableAt
    (Metric.isOpen_ball.mem_nhds m)).hasDerivAt using 1
  rw [← (Complex.hasSum_deriv_of_summable_norm hu d' Metric.isOpen_ball bound m).tsum_eq, cons_vector, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [(d l 0).deriv, hf]
  simp only [Option.elim, mul_zero, add_zero]
  ring

theorem existence_rat_approximation_C21 (h : pure_shimura_bounds_composite_structure Ω) (N : ℕ) (a : V ν) (j : Option ν) : ∃ (κ : ℂ) (c : ℝ → ℂ) (γ : ℝ → V ν), κ ≠ 0 ∧
    c 0 = 1 ∧ γ 0 = a ∧ ∀ b, HasDerivAt (fun s => c s * pointwise_algebraic_independence_and_height_bound N Ω (γ s) b) (κ * param_matrix N Ω a b j) 0 := by
  obtain _ | i := j
  · exact ⟨1, fun s => 1 + s, fun _ => a, one_ne_zero, by simp, rfl, fun b =>
      ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add 1).mul_const _⟩
  refine ⟨2 * Real.pi * Complex.I, fun s => ex (a.1 i * s), fun s => a + (0, Pi.single i s),
    Complex.two_pi_I_ne_zero, by simp [complex_exponential_at_zero_equals_one], by simp, fun b => ?_⟩
  have d := theta_series_derivative_at_zero h (a + scaled_y0 b) i
  rw [← Complex.ofReal_zero] at d
  convert d.comp_ofReal.const_mul (ex (sym (scaled_y0 b) a)) using 1
  · funext s
    have e : cast_to_complex (Pi.single i s) = Pi.single i (s : ℂ) := funext fun u => by
      simp only [cast_to_complex, Pi.single_apply]
      split_ifs <;> simp
    simp only [pointwise_algebraic_independence_and_height_bound, param_matrix, of_apply, cons_vector, Option.elim, one_mul, ← tsum_mul_left, ← exp_addition_formula]
    refine tsum_congr fun l => congrArg ex ?_
    simp only [sym, Prod.fst_add, Prod.snd_add, add_zero, real_to_complex_additive, e, dotProduct_add, dotProduct_single,
      Pi.add_apply]
    push_cast
    ring
  · simp only [param_matrix, of_apply]
    ring

theorem symmetric_matrix_vanishing_condition_holds : homogeneous_derivative_vanishing := by
  intro g N k Ω Q h hQ Q₀ a j
  obtain ⟨κ, c, γ, infinite_place_coefficient_data, c₀, γ₀, d⟩ := existence_rat_approximation_C21 h N a j
  have e := deriv_eval_mvPoly_zero (x := fun s => c s • pointwise_algebraic_independence_and_height_bound N Ω (γ s)) d Q
  simp only [homogeneous_eval_scaling_group_action_height_bounds hQ, Q₀, mul_zero, c₀, γ₀, one_smul] at e
  refine mul_left_cancel₀ infinite_place_coefficient_data ?_
  rw [mul_zero, ← e.unique (hasDerivAt_const _ _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end matrix_quadratic_forms
