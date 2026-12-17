import Proofs.periodic_quadratic_forms

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open MvPolynomial Matrix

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
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X, add_mul,
      Finset.sum_add_distrib,
      Finset.sum_mul]
    rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu.symm]) (by simp), add_comm]
    simp only [Pi.single_eq_same, map_one, mul_one]
    exact congrArg (· + _) (Finset.sum_congr rfl fun u _ => by ring)

theorem eval_homogeneous_smul_matrix_quadratic_forms {σ : Type} {k : ℕ} {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (c : ℂ)
    (x : σ → ℂ) : eval (c • x) Q = c ^ k * eval x Q := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ v ∈ d.support, d v = k := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hQ (mem_support_iff.1 hd)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, e]
  ring

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem has_deriv_at_theta_series (h : valid_kahler_potential Ω) (a : phase_space_pair ν) (i : ν) :
    HasDerivAt (fun s : ℂ => ∑' l : ν → ℤ, complex_exponential_factor ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i =>
      (l i : ℂ) + a.1 i) +
      (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ embed_real_to_complex_gaussian_sum_identities a.2 + 2 * ((l i : ℂ) + a.1 i) * s))
      (2 * Real.pi * Complex.I * gaussian_sum_kernel Ω a (some i)) 0 := by
  obtain ⟨c, c₀, hc⟩ := posdef_l1_squared_bound h.2
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun s => complex_exponential_factor (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a + 2 * a.1 i * s))
    (complex_exp_differentiable_gaussian_sum_identities.continuous.comp (by fun_prop)).continuousOn
  set f : (ν → ℤ) → ℂ → ℂ :=
    fun l s => complex_exponential_factor ((fun i => (l i : ℂ) + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => (l i : ℂ) + a.1 i) +
      (fun i => 2 * (l i : ℂ) + a.1 i) ⬝ᵥ embed_real_to_complex_gaussian_sum_identities a.2 + 2 * ((l i : ℂ) + a.1 i) * s) with hf
  have d : ∀ l s, HasDerivAt (f l) (Real.pi * Complex.I * (2 * ((l i : ℂ) + a.1 i) * 1) * f l s)
    s := fun l s =>
    has_deriv_at_theta_composition (((hasDerivAt_id s).const_mul _).const_add _)
  have hu := (summable_exp_neg_abs_sum (n := ν)).mul_left
    (B * Real.exp (Real.pi * ((2 * (‖shifted_momentum Ω a‖ + 1) + 1) ^ 2 / (4 * (c / 2)))))
  have bound : ∀ l, ∀ s ∈ Metric.ball (0 : ℂ) 1, ‖f l s‖ ≤ B * Real.exp (Real.pi *
      ((2 * (‖shifted_momentum Ω a‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) * Real.exp (-∑ i, |(l i : ℝ)|) :=
        fun l s hs => by
    have e : f l s = complex_exponential_factor (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a + 2 * a.1 i * s) *
        complex_exponential_factor ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i =>
          (l i : ℂ)) + 2 • (shifted_momentum Ω a + Pi.single i s))) := by
      rw [hf, ← is_additive_to_multiplicative]
      simp only [arithmetic_identity h.1 a fun i => l i, two_smul, dotProduct_add, dotProduct_single]
      congr 1
      ring
    have hs' := hB s (Metric.ball_subset_closedBall hs)
    rw [e, norm_mul, mul_assoc B]
    refine mul_le_mul hs' (gaussian_sum_coefficient_bound_gaussian_sum_identities (Y := Ω.map Complex.im) (by
      positivity) (fun y => ?_) (fun u v => ?_)
      (fun u => ?_) l) (norm_nonneg _) ((norm_nonneg _).trans hs')
    · rw [show 2 * (c / 2) = c by ring]
      exact hc y
    · simpa using (half_pos c₀).le
    · refine (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm _ u).trans
        ((norm_add_le _ _).trans ?_))
      rw [Pi.norm_single]
      exact add_le_add_right (mem_ball_zero_iff.1 hs).le _
  have d' : ∀ l, DifferentiableOn ℂ (f l) (Metric.ball 0 1) := fun l s _ =>
    (d l s).differentiableAt.differentiableWithinAt
  have m : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  convert ((Complex.differentiableOn_tsum_of_summable_norm hu d' Metric.isOpen_ball
    bound).differentiableAt
    (Metric.isOpen_ball.mem_nhds m)).hasDerivAt using 1
  rw [← (Complex.hasSum_deriv_of_summable_norm hu d' Metric.isOpen_ball bound m).tsum_eq, gaussian_sum_kernel,
    ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [(d l 0).deriv, hf]
  simp only [Option.elim, mul_zero, add_zero]
  ring

theorem existence_rat_approximation_C21 (h : valid_kahler_potential Ω) (N : ℕ) (a : phase_space_pair ν) (j : Option ν) :
    ∃ (κ : ℂ) (c : ℝ → ℂ) (γ : ℝ → phase_space_pair ν), κ ≠ 0 ∧
    c 0 = 1 ∧ γ 0 = a ∧ ∀ b, HasDerivAt (fun s =>
      c s * lift_to_away_den N Ω (γ s) b) (κ * param_matrix N Ω a b j) 0 := by
  obtain _ | i := j
  · exact ⟨1, fun s => 1 + s, fun _ => a, one_ne_zero, by simp, rfl, fun b =>
      ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add 1).mul_const _⟩
  refine ⟨2 * Real.pi * Complex.I, fun s => complex_exponential_factor (a.1 i * s), fun s => a + (0, Pi.single i s),
    Complex.two_pi_I_ne_zero, by simp [complex_exp_zero], by simp, fun b => ?_⟩
  have d := has_deriv_at_theta_series h (a + scale_lattice_point b) i
  rw [← Complex.ofReal_zero] at d
  convert d.comp_ofReal.const_mul (complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point b) a)) using 1
  · funext s
    have e : embed_real_to_complex_gaussian_sum_identities (Pi.single i s) = Pi.single i (s : ℂ) := funext fun u => by
      simp only [embed_real_to_complex_gaussian_sum_identities, Pi.single_apply]
      split_ifs <;> simp
    simp only [lift_to_away_den, param_matrix, of_apply, gaussian_sum_kernel, Option.elim, one_mul, ← tsum_mul_left,
      ← is_additive_to_multiplicative]
    refine tsum_congr fun l => congrArg complex_exponential_factor ?_
    simp only [symplectic_form_gaussian_sum_identities, Prod.fst_add, Prod.snd_add, add_zero, complex_map_additive, e,
      dotProduct_add, dotProduct_single,
      Pi.add_apply]
    push_cast
    ring
  · simp only [param_matrix, of_apply]
    ring

theorem symmetric_matrix_vanishing_condition_holds : homogeneous_polynomial_derivative_vanishing := by
  intro g N k Ω Q h hQ Q₀ a j
  obtain ⟨κ, c, γ, infinite_place_coefficient_data, c₀, γ₀, d⟩ := existence_rat_approximation_C21 h N a j
  have e := deriv_eval_mvPoly_zero (x := fun s => c s • lift_to_away_den N Ω (γ s)) d Q
  simp only [eval_homogeneous_smul_matrix_quadratic_forms hQ, Q₀, mul_zero, c₀, γ₀, one_smul] at e
  refine mul_left_cancel₀ infinite_place_coefficient_data ?_
  rw [mul_zero, ← e.unique (hasDerivAt_const _ _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Height

theorem logHeight_eq_of_absVal_eq {L ι : Type} [Field L] [NumberField L] {x y : ι → L}
    (h : ∀ (v : AbsoluteValue L ℝ) i, v (x i) = v (y i)) : logHeight x = logHeight y := by
  classical
  have e : x = 0 ↔ y = 0 := by
    simp only [funext_iff, Pi.zero_apply, ← (AbsoluteValue.trivial (R := L) (S := ℝ)).eq_zero, h]
  by_cases hx : x = 0
  · rw [hx, e.1 hx]
  · simp only [logHeight_eq_log_mulHeight, mulHeight_eq hx, mulHeight_eq (mt e.2 hx), h]

theorem exp_int_mul_2 (n : ℤ) (t : ℂ) : complex_exponential_factor (n * t) = complex_exponential_factor t ^ n := by
  rw [complex_exponential_factor, complex_exponential_factor, ← Complex.exp_int_mul, mul_left_comm]

theorem theta_level_divisibility {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}
    (h : valid_kahler_potential Ω) {N M : ℕ} (M₀ : M ≠ 0)
    (hM : N ∣ M) (l : (ν → ℤ) × (ν → ℤ)) (b : pair_of_fin_functions ν N) :
    ∃ (n : ℤ) (r : pair_of_fin_functions ν M),
      lift_to_away_den N Ω (scaled_lattice_vector_matrix_quadratic_forms_3 M l) b = complex_exponential_factor (1 / M ^ 2) ^ n * eval_quadratic_form_on_lattice M Ω r := by
  have := NeZero.mk M₀
  obtain ⟨j, hj⟩ := hM
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  obtain ⟨u, hu⟩ : ∃ u, scale_lattice_point b = (M : ℝ)⁻¹ • cast_integer_to_real_pair u :=
    ⟨(j : ℤ) • pair_nat_to_int_cast b, by
    rw [canonical_rep_formula, lattice_map_smul_gaussian_sum_identities, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  obtain ⟨r, hr⟩ := shift_decomposition_mod_m (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show pair_nat_to_int_cast (0 : pair_of_fin_functions ν M) = 0 from rfl, zero_add, zero_add] at hq
  have e : scaled_lattice_vector_matrix_quadratic_forms_3 M l + scale_lattice_point b = scale_lattice_point r + cast_integer_to_real_pair q := by
    rw [scaled_lattice_vector_matrix_quadratic_forms_3, hu, ← smul_add, ← lattice_map_additive_gaussian_sum_identities, hq, lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities,
      smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← canonical_rep_formula]
  refine ⟨u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q.1 ⬝ᵥ q.2) - M * (q.1 ⬝ᵥ (pair_nat_to_int_cast r).2 - q.2 ⬝ᵥ
    (pair_nat_to_int_cast r).1), r, ?_⟩
  rw [equals_matrix_quadratic_forms h, gauss_kernel_twist, e, theta_shift_transformation_gaussian_sum_identities h,
    ← integer_power_neg_one, ← is_additive_to_multiplicative, ← mul_assoc, ← is_additive_to_multiplicative, ← exp_int_mul_2, eval_quadratic_form_on_lattice]
  congr 2
  rw [hu, canonical_rep_formula r, scaled_lattice_vector_matrix_quadratic_forms_3, bilinear_smul_left,
    bilinear_smul_right, bilinear_smul_right, bilinear_on_lattice_components,
    bilinear_on_lattice_components]
  push_cast
  field_simp
  ring

theorem height_preserving_approximation_holds : height_preserving_approximation := by
  intro g N M L _ _ z M₀ hM l
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, infinite_place_coefficient_data, hκ⟩ := z.polarization_condition_dual_rational_subgroup
  choose n r hr using theta_level_divisibility z.symmetric_implies M₀ hM l
  have ζ₁ : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← exp_int_mul_2, periodic_mod_two (t := 0) 1 (by
      push_cast; field_simp; ring),
      complex_exp_zero])
  refine ⟨fun b => ζ ^ n b * z.y (r b), ⟨κ, infinite_place_coefficient_data, funext fun b => ?_⟩, ?_⟩
  · simp only [hr, hκ, Pi.smul_apply, Function.comp_apply, map_mul, map_zpow₀, hζ, smul_eq_mul]
    ring
  · refine (logHeight_eq_of_absVal_eq fun v b => ?_).trans_le (logHeight_comp_le r z.y)
    have : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (n := 2 * M ^ 2) (by positivity)).1 (by
      rw [← v.map_pow, ζ₁, v.map_one])
    simp [this]

end matrix_quadratic_forms

end
