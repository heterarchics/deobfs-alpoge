import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace bounded_height_framework_2.main_multivariable_approximation

section chain_and_tails_property

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private lemma deriv_sq_integrable_by_domination {g : ℂ → E} {h : ℂ → ℝ} (hh : IntegrableOn h (ball 0 1))
    (hle : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ h z) :
    IntegrableOn (fun z => ‖deriv g z‖ ^ 2) (ball 0 1) := by
  refine Integrable.mono' hh ((aestronglyMeasurable_deriv g _).norm.pow 2) ?_
  refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact hle z hz

omit [CompleteSpace E] in
private lemma constant_function_class (c : E) : continuous_differentiable_integrable_on_unit_ball (fun _ : ℂ => c) := by
  refine ⟨continuousOn_const, differentiableOn_const c, ?_⟩
  simp only [deriv_const', norm_zero]
  exact integrableOn_zero.congr_fun (fun z _ => by simp) measurableSet_ball

omit [CompleteSpace E] in
private lemma continuous_differentiable_integrable_on_unit_ball.class_closed_under_continuous_linear_map {f : ℂ → E} (hf : continuous_differentiable_integrable_on_unit_ball f) (L : E →L[ℂ] F) : continuous_differentiable_integrable_on_unit_ball (fun z => L (f z)) := by
  refine ⟨L.continuous.comp_continuousOn hf.1, L.differentiable.comp_differentiableOn hf.2.1, ?_⟩
  refine deriv_sq_integrable_by_domination (hf.2.2.const_mul (‖L‖ ^ 2)) fun z hz => ?_
  have hd := (hf.2.1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have : HasDerivAt (fun w => L (f w)) (L (deriv f z)) z := L.hasFDerivAt.comp_hasDerivAt z hd
  rw [this.deriv, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2

private lemma square_le_two_sum_squares {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c ≤ a + b) (hc : 0 ≤ c) :
    c ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma continuous_differentiable_integrable_on_unit_ball.add {f g : ℂ → E} (hf : continuous_differentiable_integrable_on_unit_ball f) (hg : continuous_differentiable_integrable_on_unit_ball g) : continuous_differentiable_integrable_on_unit_ball (fun z => f z + g z) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  refine deriv_sq_integrable_by_domination ((hf.2.2.const_mul 2).add (hg.2.2.const_mul 2)) fun z hz => ?_
  have hfz := hf.2.1.differentiableAt (isOpen_ball.mem_nhds hz)
  have h_cond := hg.2.1.differentiableAt (isOpen_ball.mem_nhds hz)
  rw [show deriv (fun w => f w + g w) z = deriv f z + deriv g z from (hfz.hasDerivAt.add h_cond.hasDerivAt).deriv]
  exact square_le_two_sum_squares (norm_nonneg _) (norm_nonneg _) (norm_add_le _ _) (norm_nonneg _)

private lemma continuous_differentiable_integrable_on_unit_ball.sub_2 {f g : ℂ → E} (hf : continuous_differentiable_integrable_on_unit_ball f) (hg : continuous_differentiable_integrable_on_unit_ball g) : continuous_differentiable_integrable_on_unit_ball (fun z => f z - g z) := by
  refine ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, ?_⟩
  refine deriv_sq_integrable_by_domination ((hf.2.2.const_mul 2).add (hg.2.2.const_mul 2)) fun z hz => ?_
  have hfz := hf.2.1.differentiableAt (isOpen_ball.mem_nhds hz)
  have h_cond := hg.2.1.differentiableAt (isOpen_ball.mem_nhds hz)
  rw [show deriv (fun w => f w - g w) z = deriv f z - deriv g z from (hfz.hasDerivAt.sub h_cond.hasDerivAt).deriv]
  exact square_le_two_sum_squares (norm_nonneg _) (norm_nonneg _) (norm_sub_le _ _) (norm_nonneg _)

private lemma continuous_differentiable_integrable_on_unit_ball.class_closed_under_scaling {f : ℂ → E} (hf : continuous_differentiable_integrable_on_unit_ball f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    continuous_differentiable_integrable_on_unit_ball (fun z => f (r * z)) := by
  rcases hr1.eq_or_lt with rfl | hr1
  · simpa using hf
  set s : Set ℂ := (fun z => (r : ℂ) * z) ⁻¹' ball 0 1 with h_s_def
  have hs : IsOpen s := isOpen_ball.preimage (continuous_const.mul continuous_id)
  have hsub : closedBall (0 : ℂ) 1 ⊆ s := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    simp only [h_s_def, mem_preimage, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    nlinarith [norm_nonneg z]
  have hd : DifferentiableOn ℂ (fun z => f (r * z)) s :=
    hf.2.1.comp ((differentiable_const _).mul differentiable_id).differentiableOn fun z hz => hz
  refine ⟨hd.continuousOn.mono hsub, hd.mono (ball_subset_closedBall.trans hsub), ?_⟩
  have hc : ContinuousOn (deriv fun z => f (r * z)) (closedBall 0 1) :=
    ((hd.contDiffOn (n := 1) hs).continuousOn_deriv_of_isOpen hs le_rfl).mono hsub
  exact ((hc.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

end chain_and_tails_property

section Algebra

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private lemma continuous_differentiable_integrable_on_unit_ball.mul {f g : ℂ → A} (hf : continuous_differentiable_integrable_on_unit_ball f) (hg : continuous_differentiable_integrable_on_unit_ball g) : continuous_differentiable_integrable_on_unit_ball (fun z => f z * g z) := by
  refine ⟨hf.1.mul hg.1, hf.2.1.mul hg.2.1, ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.1
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.1
  refine deriv_sq_integrable_by_domination
    ((hf.2.2.const_mul (2 * K ^ 2)).add (hg.2.2.const_mul (2 * M ^ 2))) fun z hz => ?_
  have hfz := hf.2.1.differentiableAt (isOpen_ball.mem_nhds hz)
  have h_cond := hg.2.1.differentiableAt (isOpen_ball.mem_nhds hz)
  have coeff_complex_height_bound := ball_subset_closedBall hz
  have omega1_relation : 0 ≤ M := (norm_nonneg _).trans (hM z coeff_complex_height_bound)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK z coeff_complex_height_bound)
  rw [show deriv (fun w => f w * g w) z = deriv f z * g z + f z * deriv g z from
    (hfz.hasDerivAt.mul h_cond.hasDerivAt).deriv]
  have h1 : ‖deriv f z * g z‖ ≤ ‖deriv f z‖ * K :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hK z coeff_complex_height_bound) (norm_nonneg _))
  have h2 : ‖f z * deriv g z‖ ≤ M * ‖deriv g z‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hM z coeff_complex_height_bound) (norm_nonneg _))
  have := square_le_two_sum_squares (mul_nonneg (norm_nonneg _) hK0) (mul_nonneg omega1_relation (norm_nonneg _))
    ((norm_add_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _)
  have e1 : (‖deriv f z‖ * K) ^ 2 = K ^ 2 * ‖deriv f z‖ ^ 2 := by ring
  have e2 : (M * ‖deriv g z‖) ^ 2 = M ^ 2 * ‖deriv g z‖ ^ 2 := by ring
  simp only [Pi.add_apply]
  linarith

private lemma continuous_differentiable_integrable_on_unit_ball.inverse {f : ℂ → A} (hf : continuous_differentiable_integrable_on_unit_ball f) (hu : ∀ z ∈ closedBall (0 : ℂ) 1, IsUnit (f z)) :
    continuous_differentiable_integrable_on_unit_ball (fun z => Ring.inverse (f z)) := by
  have hcont : ContinuousOn (fun z => Ring.inverse (f z)) (closedBall 0 1) := fun z hz => by
    obtain ⟨u, hu'⟩ := hu z hz
    have := NormedRing.inverse_continuousAt u
    rw [hu'] at this
    exact this.comp_continuousWithinAt (hf.1 z hz)
  have fderiv_of_smooth_map_differentiable : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun w => Ring.inverse (f w))
      (-(Ring.inverse (f z) * deriv f z * Ring.inverse (f z))) z := fun z hz => by
    obtain ⟨u, hu'⟩ := hu z (ball_subset_closedBall hz)
    have hd := (hf.2.1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h0 := hasFDerivAt_ringInverse (𝕜 := ℂ) u
    rw [← Ring.inverse_unit u, hu'] at h0
    exact (h0.comp_hasDerivAt z hd).congr_deriv (by simp [ContinuousLinearMap.mulLeftRight_apply])
  refine ⟨hcont, fun z hz => (fderiv_of_smooth_map_differentiable z hz).differentiableAt.differentiableWithinAt, ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
  refine deriv_sq_integrable_by_domination (hf.2.2.const_mul (M ^ 4)) fun z hz => ?_
  have coeff_complex_height_bound := ball_subset_closedBall hz
  have omega1_relation : 0 ≤ M := (norm_nonneg _).trans (hM z coeff_complex_height_bound)
  rw [(fderiv_of_smooth_map_differentiable z hz).deriv, norm_neg]
  have h : ‖Ring.inverse (f z) * deriv f z * Ring.inverse (f z)‖ ≤ M * ‖deriv f z‖ * M := by
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hM z coeff_complex_height_bound) (norm_nonneg _))) (hM z coeff_complex_height_bound) (norm_nonneg _) ?_)
    exact mul_nonneg omega1_relation (norm_nonneg _)
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [h', sq_nonneg M, sq_nonneg (‖deriv f z‖)]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
private lemma idempotent_cross_product_identity {p q : A} (hp : p * p = p) (hq : q * q = q) :
    q * (q * p + (1 - q) * (1 - p)) = (q * p + (1 - q) * (1 - p)) * p := by
  have hq' : q * (1 - q) = 0 := by rw [mul_sub, mul_one, hq, sub_self]
  have hp' : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have h1 : q * ((1 - q) * (1 - p)) = 0 := by rw [← mul_assoc, hq', zero_mul]
  have h2 : (1 - q) * (1 - p) * p = 0 := by rw [mul_assoc, hp', mul_zero]
  rw [mul_add, h1, add_mul, h2, ← mul_assoc, hq, mul_assoc, hp]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
private lemma idempotent_convex_comb_rewrite {p q : A} (hp : p * p = p) :
    q * p + (1 - q) * (1 - p) = 1 - (p - q) * (p + p - 1) := by
  have : (p - q) * (p + p - 1) = p * p + p * p - p - q * p - q * p + q := by noncomm_ring
  rw [this, hp]
  noncomm_ring

omit [NormedAlgebra ℂ A] in
private lemma idempotent_convex_comb_is_unit {p q : A} (hp : p * p = p) {K : ℝ} (hK : 2 * ‖p‖ + ‖(1 : A)‖ ≤ K)
    (hpq : ‖p - q‖ * K < 1) : IsUnit (q * p + (1 - q) * (1 - p)) := by
  rw [idempotent_convex_comb_rewrite hp]
  have hle : ‖(p - q) * (p + p - 1)‖ < 1 := by
    refine lt_of_le_of_lt ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) hpq
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_add_le p p]
  exact ⟨Units.oneSub _ hle, Units.val_oneSub _ hle⟩

private def iterative_product (T : ℕ → ℂ → A) : ℕ → ℂ → A
  | 0 => fun _ => 1
  | i + 1 => fun z => T i z * iterative_product T i z

private theorem idempotent_analytic_factorization (P : ℂ → A) (hP : continuous_differentiable_integrable_on_unit_ball P)
    (fiber_product_construction : ∀ z ∈ closedBall (0 : ℂ) 1, P z * P z = P z) :
    ∃ U W : ℂ → A, continuous_differentiable_integrable_on_unit_ball U ∧ continuous_differentiable_integrable_on_unit_ball W ∧ ∀ z ∈ closedBall (0 : ℂ) 1, W z * U z = 1 ∧ P z * U z = U z * P 0 := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hP.1
  set K : ℝ := 2 * |M| + ‖(1 : A)‖ + 1 with h_k_def
  have hK : 0 < K := by positivity
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hP.1) (1 / K) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm0 : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 1 / δ).trans hm
  have h_m_le_delta : 1 / (m : ℝ) < δ := by
    rw [div_lt_iff₀ hm0]; rw [div_lt_iff₀ hδ] at hm; linarith
  set t : ℕ → ℝ := fun i => min (i / m) 1 with h_t_def_2
  have height_of_finite_family_nonneg : ∀ i, 0 ≤ t i := fun i => le_min (by positivity) zero_le_one
  have flat_subproperty_from_valuation_separation : ∀ i, t i ≤ 1 := fun i => min_le_right _ _
  have h_step_bound_2 : ∀ i, |t (i + 1) - t i| ≤ 1 / m := fun i => by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp only [sub_self, abs_zero]
    rw [max_le_iff]
    refine ⟨le_of_eq ?_, by positivity⟩
    rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, abs_of_pos (by positivity)]
  have hmem : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, (t i : ℂ) * z ∈ closedBall (0 : ℂ) 1 := fun i z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (height_of_finite_family_nonneg i)]
    nlinarith [height_of_finite_family_nonneg i, flat_subproperty_from_valuation_separation i, norm_nonneg z]
  set Q : ℕ → ℂ → A := fun i z => P (t i * z) with def_q
  set T : ℕ → ℂ → A := fun i z => Q (i + 1) z * Q i z + (1 - Q (i + 1) z) * (1 - Q i z)
  have h_good_limit_3 : ∀ i, continuous_differentiable_integrable_on_unit_ball (Q i) := fun i => hP.class_closed_under_scaling (height_of_finite_family_nonneg i) (flat_subproperty_from_valuation_separation i)
  have h_idempotent_7 : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, Q i z * Q i z = Q i z := fun i z hz => fiber_product_construction _ (hmem i z hz)
  have good_limit : ∀ i, continuous_differentiable_integrable_on_unit_ball (T i) := fun i =>
    ((h_good_limit_3 (i + 1)).mul (h_good_limit_3 i)).add
      (((constant_function_class 1).sub_2 (h_good_limit_3 (i + 1))).mul ((constant_function_class 1).sub_2 (h_good_limit_3 i)))
  have h_is_unit_12 : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, IsUnit (T i z) := fun i z hz => by
    refine idempotent_convex_comb_is_unit (h_idempotent_7 i z hz) (K := K) ?_ ?_
    · have := hM _ (hmem i z hz)
      simp only [def_q, h_k_def]
      linarith [le_abs_self M]
    · have hd : dist ((t (i + 1) : ℂ) * z) (t i * z) < δ := by
        rw [dist_eq_norm, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [mem_closedBall_zero_iff] at hz
        calc |t (i + 1) - t i| * ‖z‖ ≤ 1 / m * 1 :=
              mul_le_mul (h_step_bound_2 i) hz (norm_nonneg _) (by positivity)
          _ < δ := by rw [mul_one]; exact h_m_le_delta
      have := hunif _ (hmem (i + 1) z hz) _ (hmem i z hz) hd
      rw [dist_eq_norm, ← norm_neg, neg_sub] at this
      calc ‖Q i z - Q (i + 1) z‖ * K < 1 / K * K := mul_lt_mul_of_pos_right this hK
        _ = 1 := by field_simp
  have hchain : ∀ i, continuous_differentiable_integrable_on_unit_ball (iterative_product T i) ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      IsUnit (iterative_product T i z) ∧ Q i z * iterative_product T i z = iterative_product T i z * P 0 := by
    intro i
    induction i with
    | zero =>
      refine ⟨constant_function_class 1, fun z _ => ⟨isUnit_one, ?_⟩⟩
      simp [iterative_product, def_q, h_t_def_2]
    | succ i ih =>
      refine ⟨(good_limit i).mul ih.1, fun z hz => ⟨(h_is_unit_12 i z hz).mul (ih.2 z hz).1, ?_⟩⟩
      simp only [iterative_product]
      rw [← mul_assoc, idempotent_cross_product_identity (h_idempotent_7 i z hz) (h_idempotent_7 (i + 1) z hz), mul_assoc, (ih.2 z hz).2,
        mul_assoc]
  refine ⟨iterative_product T m, fun z => Ring.inverse (iterative_product T m z), (hchain m).1,
    (hchain m).1.inverse fun z hz => ((hchain m).2 z hz).1, fun z hz => ⟨?_, ?_⟩⟩
  · exact Ring.inverse_mul_cancel _ ((hchain m).2 z hz).1
  · have h := ((hchain m).2 z hz).2
    have htm : t m = 1 := by simp [h_t_def_2, hm0.ne']
    simpa [def_q, htm] using h

end Algebra

theorem analytic_projection_factorization_holds : analytic_projection_factorization := by
  intro N P hP fiber_product_construction
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedAlgebra
  have : CompleteSpace (Matrix (Fin N) (Fin N) ℂ) := FiniteDimensional.complete ℂ _
  let e : (Fin N → Fin N → ℂ) →L[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℂ).toLinearMap
  let e' : Matrix (Fin N) (Fin N) ℂ →L[ℂ] (Fin N → Fin N → ℂ) :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℂ).symm.toLinearMap
  obtain ⟨U, W, hU, hW, h⟩ := idempotent_analytic_factorization (fun z => e (P z)) (hP.class_closed_under_continuous_linear_map e) fiber_product_construction
  exact ⟨fun z => e' (U z), fun z => e' (W z), hU.class_closed_under_continuous_linear_map e', hW.class_closed_under_continuous_linear_map e', h⟩

end bounded_height_framework_2.main_multivariable_approximation
