import Proofs.gram_determinant_potential

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework.main_multivariable_approximation.norm_sq_deriv_integrability

variable {N : ℕ}

private lemma norm_sq_smul_norm_sq_properties_and_scaling (c : ℂ) (u : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (c • u) = ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation u := by
  simp [squared_norm_sum_main_multivariable_approximation, Finset.mul_sum, mul_pow]

private lemma squared_norm_continuous_on_complex_vectors : Continuous (fun u : complex_vector_main_multivariable_approximation N => squared_norm_sum_main_multivariable_approximation u) := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

private lemma squared_norm_vector_upper_bound (u : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation u ≤ N * ‖u‖ ^ 2 := by
  unfold squared_norm_sum_main_multivariable_approximation
  calc ∑ i, ‖u i‖ ^ 2 ≤ ∑ _i : Fin N, ‖u‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
    _ = N * ‖u‖ ^ 2 := by simp

private lemma norm_squared_upper_bound_norm_integral_bounds_2 (u : complex_vector_main_multivariable_approximation N) : ‖u‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation u := by
  have h0 : 0 ≤ squared_norm_sum_main_multivariable_approximation u := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hn : ‖u‖ ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc ‖u‖ ^ 2 ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation u) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = squared_norm_sum_main_multivariable_approximation u := Real.sq_sqrt h0

theorem deriv_ratio_expansion {y x v w r : ℂ → complex_vector_main_multivariable_approximation N} {a : ℂ → ℂ} {t z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hy : ∀ u ∈ closedBall (0 : ℂ) 1, y u = x u + t • v u + t ^ 2 • w u + t ^ 3 • r u)
    (hx : DifferentiableAt ℂ x z) (fatou_component : DifferentiableAt ℂ v z) (hw : DifferentiableAt ℂ w z)
    (hr : DifferentiableAt ℂ r z) (ha : DifferentiableAt ℂ a z) :
    squared_norm_sum_main_multivariable_approximation (deriv (fun u => exp (-t * a u) • y u) z) / squared_norm_sum_main_multivariable_approximation (exp (-t * a z) • y z) =
      squared_norm_sum_main_multivariable_approximation (deriv x z + t • deriv v z + t ^ 2 • deriv w z + t ^ 3 • deriv r z -
        (t * deriv a z) • (x z + t • v z + t ^ 2 • w z + t ^ 3 • r z)) /
        squared_norm_sum_main_multivariable_approximation (x z + t • v z + t ^ 2 • w z + t ^ 3 • r z) := by
  have hyz : y =ᶠ[𝓝 z] fun u => x u + t • v u + t ^ 2 • w u + t ^ 3 • r u := by
    filter_upwards [isOpen_ball.mem_nhds hz] with u hu using hy u (ball_subset_closedBall hu)
  have hdy : HasDerivAt y (deriv x z + t • deriv v z + t ^ 2 • deriv w z + t ^ 3 • deriv r z) z :=
    (((hx.hasDerivAt.add (fatou_component.hasDerivAt.const_smul t)).add (hw.hasDerivAt.const_smul (t ^ 2))).add
      (hr.hasDerivAt.const_smul (t ^ 3))).congr_of_eventuallyEq hyz
  have h_y_decomp : y z = x z + t • v z + t ^ 2 • w z + t ^ 3 • r z := hy z (ball_subset_closedBall hz)
  have he : HasDerivAt (fun u => exp (-t * a u)) (exp (-t * a z) * (-t * deriv a z)) z :=
    (ha.hasDerivAt.const_mul (-t)).cexp
  have hd := he.smul hdy
  rw [show (fun u => exp (-t * a u) • y u) = (fun u => exp (-t * a u)) • y from rfl, hd.deriv, h_y_decomp]
  set D := deriv x z + t • deriv v z + t ^ 2 • deriv w z + t ^ 3 • deriv r z
  set P := x z + t • v z + t ^ 2 • w z + t ^ 3 • r z
  have coefficient_vector_from_roots : exp (-t * a z) • D + (exp (-t * a z) * (-t * deriv a z)) • P =
      exp (-t * a z) • (D - (t * deriv a z) • P) := by
    rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  rw [coefficient_vector_from_roots, norm_sq_smul_norm_sq_properties_and_scaling, norm_sq_smul_norm_sq_properties_and_scaling]
  have kernel_nonzero : ‖exp (-t * a z)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (exp_ne_zero _))
  rw [mul_div_mul_left _ _ kernel_nonzero]

theorem deriv_integrable_analytic {f : ℂ → complex_vector_main_multivariable_approximation N} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => squared_norm_sum_main_multivariable_approximation (deriv f z)) (ball 0 1) := by
  have hc : ContinuousOn (fun z => squared_norm_sum_main_multivariable_approximation (deriv f z)) (closedBall 0 1) :=
    squared_norm_continuous_on_complex_vectors.comp_continuousOn hf.deriv.continuousOn
  exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

theorem deriv_norm_sq_integrable_scalar {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) := by
  have hc : ContinuousOn (fun z => ‖deriv f z‖ ^ 2) (closedBall 0 1) :=
    (hf.deriv.continuousOn.norm).pow 2
  exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma deriv_norm_sq_integrable {f : ℂ → complex_vector_main_multivariable_approximation N} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) := by
  have hc : ContinuousOn (fun z => ‖deriv f z‖ ^ 2) (closedBall 0 1) :=
    (hf.deriv.continuousOn.norm).pow 2
  exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

theorem integral_deriv_bound {T : ℝ} {f : ℂ → complex_vector_main_multivariable_approximation N} (hf : analytic_bounded_on_unit_ball T f) :
    ∫ z in ball (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (deriv f z) ≤ N * T := by
  obtain ⟨han, -, hT⟩ := hf
  calc ∫ z in ball (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (deriv f z) ≤ ∫ z in ball (0 : ℂ) 1, (N : ℝ) * ‖deriv f z‖ ^ 2 :=
        integral_mono (deriv_integrable_analytic han) ((deriv_norm_sq_integrable han).const_mul _)
          fun z => squared_norm_vector_upper_bound _
    _ = N * ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 := integral_const_mul _ _
    _ ≤ N * T := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg N)

theorem inner_product_lower_bound_norm_sq_deriv_integrability {T : ℝ} {l x : complex_vector_main_multivariable_approximation N} (h : l ⬝ᵥ x = 1) (hl : ‖l‖ ≤ T) :
    (1 / ((N : ℝ) * |T| + 1)) ^ 2 ≤ squared_norm_sum_main_multivariable_approximation x := by
  have h1 : (1 : ℝ) ≤ N * |T| * ‖x‖ := by
    have : ‖l ⬝ᵥ x‖ ≤ ∑ i, ‖l i‖ * ‖x i‖ := by
      unfold dotProduct
      exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    rw [h, norm_one] at this
    refine this.trans ?_
    calc ∑ i, ‖l i‖ * ‖x i‖ ≤ ∑ _i : Fin N, |T| * ‖x‖ :=
          Finset.sum_le_sum fun i _ => mul_le_mul ((norm_le_pi_norm l i).trans (hl.trans (le_abs_self T)))
            (norm_le_pi_norm x i) (norm_nonneg _) (abs_nonneg T)
      _ = N * |T| * ‖x‖ := by simp [mul_assoc]
  have hpos : (0 : ℝ) < N * |T| + 1 := by positivity
  have hx : 1 / ((N : ℝ) * |T| + 1) ≤ ‖x‖ := by
    rw [div_le_iff₀ hpos]
    nlinarith [norm_nonneg x]
  exact (pow_le_pow_left₀ (by positivity) hx 2).trans (norm_squared_upper_bound_norm_integral_bounds_2 x)

end bounded_height_framework.main_multivariable_approximation.norm_sq_deriv_integrability
