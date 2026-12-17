import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder ComplexConjugate

namespace bounded_height_framework.main_multivariable_approximation

variable {N : ℕ}

private lemma variance_le_norm_sq (v : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation v ≤ N * ‖v‖ ^ 2 := by
  unfold squared_norm_sum_main_multivariable_approximation
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private lemma norm_sq_product_lower_bound (u v : complex_vector_main_multivariable_approximation N) (h : u ⬝ᵥ v = 1) : 1 ≤ squared_norm_sum_main_multivariable_approximation u * squared_norm_sum_main_multivariable_approximation v := by
  have h1 : (1 : ℝ) ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    calc (1 : ℝ) = ‖u ⬝ᵥ v‖ := by simp [h]
      _ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
        unfold dotProduct; exact (norm_sum_le _ _).trans (le_of_eq (by simp))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  have h3 : 0 ≤ ∑ i, ‖u i‖ * ‖v i‖ := Finset.sum_nonneg fun i _ => by positivity
  unfold squared_norm_sum_main_multivariable_approximation; nlinarith

private lemma norm_sq_smul_norm_sq_properties_and_scaling (c : ℂ) (v : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (c • v) = ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v := by
  simp [squared_norm_sum_main_multivariable_approximation, Finset.mul_sum, mul_pow]

private lemma continuous_on_implies_integrable_on {E : Type} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : ContinuousOn f (closedBall 0 1)) : IntegrableOn f (ball 0 1) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma deriv_sq_integrable_on_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) :=
  continuous_on_implies_integrable_on (hf.deriv.continuousOn.norm.pow 2)

private lemma max_modulus_principle_closed_ball {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) {K : ℝ}
    (h : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ ≤ K) : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ K := by
  intro z hz
  have hd : DiffContOnCl ℂ f (ball 0 1) := by
    refine ⟨fun w hw => (hf w (ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt, ?_⟩
    rw [closure_ball 0 one_ne_zero]; exact fun w hw => (hf w hw).continuousAt.continuousWithinAt
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd (fun w hw => h w ?_) ?_
  · rwa [frontier_ball 0 one_ne_zero] at hw
  · rwa [closure_ball 0 one_ne_zero]

private lemma deriv_sq_bound_scalar_product {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {c : ℂ → ℂ} {f : ℂ → E}
    {a b A B : ℝ} (hc : AnalyticOnNhd ℂ c (closedBall 0 1)) (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hca : ∀ z ∈ closedBall (0 : ℂ) 1, ‖c z‖ ≤ a) (hfb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ b)
    (hA : ∫ z in ball (0 : ℂ) 1, ‖deriv c z‖ ^ 2 ≤ A) (hB : ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ B) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => c z • f z) z‖ ^ 2 ≤ 2 * (b ^ 2 * A + a ^ 2 * B) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans (hca 0 (mem_closedBall_self zero_le_one))
  have hb : 0 ≤ b := (norm_nonneg _).trans (hfb 0 (mem_closedBall_self zero_le_one))
  have hi := ((deriv_sq_integrable_on_ball hc).const_mul (b ^ 2)).add ((deriv_sq_integrable_on_ball hf).const_mul (a ^ 2))
  calc ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => c z • f z) z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, 2 * (b ^ 2 * ‖deriv c z‖ ^ 2 + a ^ 2 * ‖deriv f z‖ ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) (hi.const_mul 2)
          ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_))
        have hz' := ball_subset_closedBall hz
        dsimp only
        have hd : deriv (fun z => c z • f z) z = c z • deriv f z + deriv c z • f z :=
          ((hc z hz').differentiableAt.hasDerivAt.smul (hf z hz').differentiableAt.hasDerivAt).deriv
        rw [hd]
        have h1 := norm_add_le (c z • deriv f z) (deriv c z • f z)
        rw [norm_smul, norm_smul] at h1
        have h2 := mul_le_mul_of_nonneg_right (hca z hz') (norm_nonneg (deriv f z))
        have h3 := mul_le_mul_of_nonneg_left (hfb z hz') (norm_nonneg (deriv c z))
        have h4 := norm_nonneg (c z • deriv f z + deriv c z • f z)
        have h5 := pow_le_pow_left₀ h4 (h1.trans (add_le_add h2 h3)) 2
        nlinarith [sq_nonneg (a * ‖deriv f z‖ - ‖deriv c z‖ * b)]
    _ = 2 * ((b ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv c z‖ ^ 2) + a ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2) := by
        rw [integral_const_mul, integral_add ((deriv_sq_integrable_on_ball hc).const_mul _)
          ((deriv_sq_integrable_on_ball hf).const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ 2 * (b ^ 2 * A + a ^ 2 * B) := by
        nlinarith [mul_le_mul_of_nonneg_left hA (sq_nonneg b), mul_le_mul_of_nonneg_left hB (sq_nonneg a)]

private lemma deriv_sq_bound_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f g : ℂ → E} {A B : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    (hA : ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ A) (hB : ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ B) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => f z + g z) z‖ ^ 2 ≤ 2 * (A + B) := by
  have hi := (deriv_sq_integrable_on_ball hf).add (deriv_sq_integrable_on_ball hg)
  calc ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => f z + g z) z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, 2 * (‖deriv f z‖ ^ 2 + ‖deriv g z‖ ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) (hi.const_mul 2)
          ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_))
        have hz' := ball_subset_closedBall hz
        dsimp only
        have hd : deriv (fun z => f z + g z) z = deriv f z + deriv g z :=
          ((hf z hz').differentiableAt.hasDerivAt.add (hg z hz').differentiableAt.hasDerivAt).deriv
        rw [hd]
        have h1 := norm_add_le (deriv f z) (deriv g z)
        have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖deriv f z‖ - ‖deriv g z‖)]
    _ = 2 * ((∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2) + ∫ z in ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2) := by
        rw [integral_const_mul, integral_add (deriv_sq_integrable_on_ball hf) (deriv_sq_integrable_on_ball hg)]
    _ ≤ 2 * (A + B) := by linarith

private lemma deriv_sq_bound_composition {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (P : E →L[ℂ] F) (hP : ‖P‖ ≤ 1) {f : ℂ → E} {A : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hA : ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ A) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => P (f z)) z‖ ^ 2 ≤ A := by
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity)
    (deriv_sq_integrable_on_ball hf) ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_))) hA
  have hd := (hf z (ball_subset_closedBall hz)).differentiableAt.hasDerivAt
  dsimp only
  have hd' : deriv (fun z => P (f z)) z = P (deriv f z) := (P.hasFDerivAt.comp_hasDerivAt z hd).deriv
  rw [hd']
  have h1 : ‖P (deriv f z)‖ ≤ ‖deriv f z‖ :=
    (P.le_opNorm _).trans (by nlinarith [norm_nonneg (deriv f z), norm_nonneg P])
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

private lemma exp_composition_deriv_bound {η : ℂ → ℂ} {K : ℝ} (hη : AnalyticOnNhd ℂ η (closedBall 0 1))
    (hK : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exp (η z)‖ ≤ K) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => exp (η z)) z‖ ^ 2 ≤ K ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity)
    ((deriv_sq_integrable_on_ball hη).const_mul _) ((ae_restrict_iff' measurableSet_ball).2
      (Eventually.of_forall fun z hz => ?_))
  have hz' := ball_subset_closedBall hz
  dsimp only
  rw [((hη z hz').differentiableAt.hasDerivAt.cexp).deriv, norm_mul, mul_pow]
  gcongr
  exact hK z hz'


private lemma analytic_boundary_normalization_to_unit_norm (hL : analytic_real_to_complex_decomposition) {X : ℂ → complex_vector_main_multivariable_approximation N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (h0 : ∀ z ∈ sphere (0 : ℂ) 1, X z ≠ 0) :
    ∃ η : ℂ → ℂ, AnalyticOnNhd ℂ η (closedBall 0 1) ∧ ∀ z ∈ sphere (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (exp (η z) • X z) = 1 := by
  have hsum : ∀ z, ∑ i, conj (X z i) * X z i = (squared_norm_sum_main_multivariable_approximation (X z) : ℂ) := by
    intro z; simp [squared_norm_sum_main_multivariable_approximation, Complex.conj_mul']
  have hpos : ∀ z ∈ sphere (0 : ℂ) 1, 0 < squared_norm_sum_main_multivariable_approximation (X z) := by
    intro z hz
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h0 z hz)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun j _ => sq_nonneg ‖X z j‖)
      (Finset.mem_univ i))
  have hf : AnalyticOnNhd ℝ (fun z => -Complex.log (∑ i, conj (X z i) * X z i)) (sphere 0 1) := by
    intro z hz
    have h_xc_apply : AnalyticAt ℝ X z := (hX z (sphere_subset_closedBall hz)).restrictScalars
    have hs : AnalyticAt ℝ (fun t => ∑ i, conj (X t i) * X t i) z := by
      refine Finset.analyticAt_fun_sum _ fun i _ => ?_
      have hi : AnalyticAt ℝ (fun t => X t i) z :=
        ((ContinuousLinearMap.proj i : complex_vector_main_multivariable_approximation N →L[ℝ] ℂ).analyticAt _).comp h_xc_apply
      exact (((conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).analyticAt _ |>.comp hi).mul hi
    have hmem : (∑ i, conj (X z i) * X z i) ∈ slitPlane := by
      rw [hsum]; exact ofReal_mem_slitPlane.mpr (hpos z hz)
    exact (AnalyticAt.comp (g := Complex.log) (f := fun t => ∑ i, conj (X t i) * X t i)
      (analyticAt_clog hmem).restrictScalars hs).neg
  obtain ⟨a, b, ha, hb, hab⟩ := hL _ hf
  refine ⟨fun z => (1 / 2 : ℂ) * (a z + b z), fun z hz => analyticAt_const.mul ((ha z hz).add (hb z hz)),
    fun z hz => ?_⟩
  have h1 := congrArg Complex.re (hab z hz)
  rw [hsum, ← Complex.ofReal_log (hpos z hz).le] at h1
  simp only [neg_re, ofReal_re, add_re, Complex.star_def, conj_re] at h1
  have h2 : squared_norm_sum_main_multivariable_approximation (exp ((1 / 2 : ℂ) * (a z + b z)) • X z)
      = Real.exp ((a z).re + (b z).re) * squared_norm_sum_main_multivariable_approximation (X z) := by
    simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, Complex.norm_exp]
    congr 1
    rw [← Real.exp_nat_mul]; congr 1; simp
  rw [h2, ← h1, Real.exp_neg, Real.exp_log (hpos z hz)]
  exact inv_mul_cancel₀ (hpos z hz).ne'


private lemma log_norm_sq_deriv_formula_main_multivariable_approximation {Y : ℂ → complex_vector_main_multivariable_approximation N} {h : ℂ → ℂ} {z : ℂ} (hY : AnalyticAt ℂ Y z)
    (hh : AnalyticAt ℂ h z) (log_height_nonneg_5 : Y z ≠ 0) :
    ContDiffAt ℝ 1 (fun t => Complex.log (∑ i, conj (Y t i) * Y t i) * h t) z ∧
    complex_holomorphic_derivative (fun t => Complex.log (∑ i, conj (Y t i) * Y t i) * h t) z 1 =
      h z * ((∑ i, Y z i * conj (deriv Y z i)) / (squared_norm_sum_main_multivariable_approximation (Y z) : ℂ)) := by
  have hwz : ∑ i, conj (Y z i) * Y z i = (squared_norm_sum_main_multivariable_approximation (Y z) : ℂ) := by simp [squared_norm_sum_main_multivariable_approximation, Complex.conj_mul']
  have hpos : 0 < squared_norm_sum_main_multivariable_approximation (Y z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 log_height_nonneg_5
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩
  have h_swap_in_slit_plane : ∑ i, conj (Y z i) * Y z i ∈ slitPlane := by rw [hwz]; exact ofReal_mem_slitPlane.2 hpos
  have h_diag_nonneg : ∀ i, AnalyticAt ℂ (fun t => Y t i) z := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt _).comp hY
  have h_analytic_conj : ∀ i, AnalyticAt ℝ (fun t => conj (Y t i)) z := fun i => by
    simpa [Function.comp_def] using ((conjCLE : ℂ →L[ℝ] ℂ).analyticAt _).comp ((h_diag_nonneg i).restrictScalars (𝕜 := ℝ))
  have hwa : AnalyticAt ℝ (fun t => ∑ i, conj (Y t i) * Y t i) z :=
    Finset.analyticAt_fun_sum _ fun i _ => (h_analytic_conj i).fun_mul ((h_diag_nonneg i).restrictScalars (𝕜 := ℝ))
  refine ⟨((((analyticAt_clog h_swap_in_slit_plane).restrictScalars (𝕜 := ℝ)).comp (f := fun t => ∑ i, conj (Y t i) * Y t i) hwa).mul
    (hh.restrictScalars (𝕜 := ℝ))).contDiffAt, ?_⟩
  have finite_set_x : ∀ i, HasFDerivAt (fun t => Y t i)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv Y z i)).restrictScalars ℝ) z := fun i =>
    ((hasDerivAt_pi.1 hY.differentiableAt.hasDerivAt) i).hasFDerivAt.restrictScalars ℝ
  have hcf : ∀ i, HasFDerivAt (fun t => conj (Y t i)) ((conjCLE : ℂ →L[ℝ] ℂ).comp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv Y z i)).restrictScalars ℝ)) z := fun i => by
    simpa [Function.comp_def] using (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z (finite_set_x i)
  have hw := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hcf i).fun_mul (finite_set_x i)
  have nonvanishing_log_representation := (hasStrictDerivAt_log h_swap_in_slit_plane).hasDerivAt.comp_hasFDerivAt z hw
  have hhf := (hh.differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have hg : HasFDerivAt (fun t => Complex.log (∑ i, conj (Y t i) * Y t i) * h t) _ z := nonvanishing_log_representation.fun_mul hhf
  unfold complex_holomorphic_derivative
  rw [hg.fderiv]
  simp [hwz]
  have e1 : ∑ x, (conj (Y z x) * deriv Y z x + Y z x * conj (deriv Y z x)) =
      (∑ x, conj (Y z x) * deriv Y z x) + ∑ x, Y z x * conj (deriv Y z x) := Finset.sum_add_distrib
  have e2 : ∑ x, (conj (Y z x) * (I * deriv Y z x) + -(Y z x * (I * conj (deriv Y z x)))) =
      I * (∑ x, conj (Y z x) * deriv Y z x) - I * ∑ x, Y z x * conj (deriv Y z x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1; ext; ring
  rw [e1, e2]
  linear_combination ((log (squared_norm_sum_main_multivariable_approximation (Y z) : ℂ) * deriv h z + h z * (squared_norm_sum_main_multivariable_approximation (Y z) : ℂ)⁻¹ *
    ((∑ x, conj (Y z x) * deriv Y z x) - ∑ x, Y z x * conj (deriv Y z x))) / 2) * I_sq


private lemma squared_norm_continuous_on_complex_vectors : Continuous (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma norm_pos_on_sphere {v : complex_vector_main_multivariable_approximation N} (fatou_component : v ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 fatou_component
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma norm_ratio_identity_main_multivariable_approximation (c a : ℂ) (x v : complex_vector_main_multivariable_approximation N) (hc : c ≠ 0) (hx : x ≠ 0) :
    squared_norm_sum_main_multivariable_approximation v / squared_norm_sum_main_multivariable_approximation x = squared_norm_sum_main_multivariable_approximation (c • (a • x + v)) / squared_norm_sum_main_multivariable_approximation (c • x) + ‖a‖ ^ 2 -
      2 * (a * ((∑ i, (c • x) i * conj ((c • (a • x + v)) i)) / (squared_norm_sum_main_multivariable_approximation (c • x) : ℂ))).re := by
  set S := ∑ i, x i * conj (a * x i + v i)
  have hsum : ∑ i, (c • x) i * conj ((c • (a • x + v)) i) = ((‖c‖ ^ 2 : ℝ) : ℂ) * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_mul]
    rw [show c * x i * (conj c * conj (a * x i + v i)) = (c * conj c) * (x i * conj (a * x i + v i)) by ring,
      Complex.mul_conj']
    push_cast; ring
  have key : squared_norm_sum_main_multivariable_approximation v = squared_norm_sum_main_multivariable_approximation (a • x + v) + ‖a‖ ^ 2 * squared_norm_sum_main_multivariable_approximation x - 2 * (a * S).re := by
    simp only [squared_norm_sum_main_multivariable_approximation, S, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
    ring
  have norm_inv_two_complex_le_one : (0 : ℝ) < ‖c‖ ^ 2 := by positivity
  have hx2 := norm_pos_on_sphere hx
  have hasFDeriv_re_of_hasDerivAt : (a * (((‖c‖ ^ 2 : ℝ) : ℂ) * S / ((‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation x : ℝ) : ℂ))).re = (a * S).re / squared_norm_sum_main_multivariable_approximation x := by
    rw [show a * (((‖c‖ ^ 2 : ℝ) : ℂ) * S / ((‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation x : ℝ) : ℂ)) = a * S / (squared_norm_sum_main_multivariable_approximation x : ℂ) by
      push_cast; field_simp]
    exact Complex.div_ofReal_re _ _
  rw [norm_sq_smul_norm_sq_properties_and_scaling, norm_sq_smul_norm_sq_properties_and_scaling, hsum, hasFDeriv_re_of_hasDerivAt, mul_div_mul_left _ _ norm_inv_two_complex_le_one.ne', key]
  field_simp

private lemma analytic_gauge_energy_decomposition (hG : circle_average_identities) {X : ℂ → complex_vector_main_multivariable_approximation N} {η : ℂ → ℂ}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0)
    (hη : AnalyticOnNhd ℂ η (closedBall 0 1)) (h1 : ∀ z ∈ sphere (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (exp (η z) • X z) = 1) :
    winding_number_integral X = winding_number_integral (fun z => exp (η z) • X z) + ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 := by
  set Y : ℂ → complex_vector_main_multivariable_approximation N := fun z => exp (η z) • X z with h_y_def_4
  have h_decomp_10 : AnalyticOnNhd ℂ Y (closedBall 0 1) := fun z hz => ((hη z hz).cexp).smul (hX z hz)
  have log_height_nonneg_5 : ∀ z ∈ closedBall (0 : ℂ) 1, Y z ≠ 0 := fun z hz => smul_ne_zero (exp_ne_zero _) (h0 z hz)
  have h_d_le_ypow : ∀ z ∈ closedBall (0 : ℂ) 1, deriv Y z = exp (η z) • (deriv η z • X z + deriv X z) := by
    intro z hz
    have h_eta_eq := (hη z hz).differentiableAt
    rw [show Y = (fun z => exp (η z)) • X from rfl, deriv_smul h_eta_eq.cexp (hX z hz).differentiableAt,
      deriv_cexp h_eta_eq, smul_add, smul_smul, add_comm]
  set r : ℂ → ℂ := fun z => (∑ i, Y z i * conj (deriv Y z i)) / (squared_norm_sum_main_multivariable_approximation (Y z) : ℂ) with hr
  have existence_special_eigenvector : ∀ z ∈ closedBall (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (deriv X z) / squared_norm_sum_main_multivariable_approximation (X z) =
      squared_norm_sum_main_multivariable_approximation (deriv Y z) / squared_norm_sum_main_multivariable_approximation (Y z) + ‖deriv η z‖ ^ 2 - 2 * (deriv η z * r z).re := by
    intro z hz
    simp only [hr, h_d_le_ypow z hz]
    exact norm_ratio_identity_main_multivariable_approximation _ _ _ _ (exp_ne_zero _) (h0 z hz)
  set g : ℂ → ℂ := fun t => Complex.log (∑ i, conj (Y t i) * Y t i) * deriv η t with hg
  have hdb : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 g z ∧ complex_holomorphic_derivative g z 1 = deriv η z * r z :=
    fun z hz => log_norm_sq_deriv_formula_main_multivariable_approximation (h_decomp_10 z hz) (hη.deriv z hz) (log_height_nonneg_5 z hz)
  have h_deriv_bound_8 : Real.circleAverage (fun z => g z * z) 0 1 = 0 := by
    refine Real.circleAverage_const_on_circle fun z hz => ?_
    rw [abs_one] at hz
    have hs : ∑ i, conj (Y z i) * Y z i = ((squared_norm_sum_main_multivariable_approximation (Y z) : ℝ) : ℂ) := by
      simp [squared_norm_sum_main_multivariable_approximation, Complex.conj_mul']
    simp only [hg, hs]
    rw [show squared_norm_sum_main_multivariable_approximation (Y z) = 1 from h1 z hz]
    simp
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∫ z in ball (0 : ℂ) 1, deriv η z * r z = 0 := by
    rw [← setIntegral_congr_fun measurableSet_ball fun z hz => (hdb z (ball_subset_closedBall hz)).2,
      hG.2 g fun z hz => (hdb z hz).1, h_deriv_bound_8, mul_zero]
  have h_continuous_ext := h_decomp_10.continuousOn
  have h_sep : ∀ z ∈ closedBall (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (Y z) ≠ 0 := fun z hz => (norm_pos_on_sphere (log_height_nonneg_5 z hz)).ne'
  have cF : ContinuousOn (fun z => squared_norm_sum_main_multivariable_approximation (deriv Y z) / squared_norm_sum_main_multivariable_approximation (Y z)) (closedBall 0 1) :=
    (squared_norm_continuous_on_complex_vectors.comp_continuousOn h_decomp_10.deriv.continuousOn).div (squared_norm_continuous_on_complex_vectors.comp_continuousOn h_continuous_ext) h_sep
  have cG : ContinuousOn (fun z => ‖deriv η z‖ ^ 2) (closedBall 0 1) := hη.deriv.continuousOn.norm.pow 2
  have cH : ContinuousOn (fun z => deriv η z * r z) (closedBall 0 1) := by
    refine hη.deriv.continuousOn.mul (ContinuousOn.div ?_ ?_ fun z hz => by exact_mod_cast h_sep z hz)
    · exact continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn h_continuous_ext).mul
        (Complex.continuous_conj.comp_continuousOn ((continuous_apply i).comp_continuousOn h_decomp_10.deriv.continuousOn))
    · exact Complex.continuous_ofReal.comp_continuousOn (squared_norm_continuous_on_complex_vectors.comp_continuousOn h_continuous_ext)
  have residue_field_alg_inst := continuous_on_implies_integrable_on cF
  have h_frame_closure := continuous_on_implies_integrable_on cG
  have h_integrable_4 := continuous_on_implies_integrable_on cH
  have iR := continuous_on_implies_integrable_on (Complex.continuous_re.comp_continuousOn cH)
  have hasFDeriv_re_of_hasDerivAt : ∫ z in ball (0 : ℂ) 1, (deriv η z * r z).re = 0 := by
    have := integral_re h_integrable_4
    simp only [RCLike.re_to_complex] at this
    rw [this, house_zero_eq_zero_house_function_and_theta_polynomials, Complex.zero_re]
  calc winding_number_integral X = ∫ z in ball (0 : ℂ) 1,
        (squared_norm_sum_main_multivariable_approximation (deriv Y z) / squared_norm_sum_main_multivariable_approximation (Y z) + ‖deriv η z‖ ^ 2 - 2 * (deriv η z * r z).re) :=
      setIntegral_congr_fun measurableSet_ball fun z hz => existence_special_eigenvector z (ball_subset_closedBall hz)
    _ = winding_number_integral Y + ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 := by
      rw [integral_sub, integral_add, integral_const_mul, hasFDeriv_re_of_hasDerivAt]
      · simp [winding_number_integral]
      all_goals first | exact residue_field_alg_inst | exact h_frame_closure | exact residue_field_alg_inst.add h_frame_closure | exact iR.const_mul 2


private lemma dual_derivations_linear_independent {k : ℕ} {F L : Fin k → complex_vector_main_multivariable_approximation N}
    (h : ∀ a b, L a ⬝ᵥ F b = if a = b then 1 else 0) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have := congrArg (fun v => L a ⬝ᵥ v) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

theorem lift_preserves_transcendental_property : lift_preserves_property_c_main_multivariable_approximation := by
  intro hG hC hL N n C T
  set K : ℝ := Real.sqrt N * T with h_k_def_2
  set E₀ : ℝ := N ^ 2 * T ^ 3 with h_disjoint_surj_2
  set T' : ℝ := max T (max (K * T) (max (2 * (T ^ 2 * (K ^ 2 * E₀) + K ^ 2 * T))
    (max (T + (K + 1) * T) (2 * (T + 2 * (T ^ 2 * (K ^ 2 * E₀) + (K + 1) ^ 2 * T)))))) with hT'
  refine ⟨T', ?_⟩
  intro X B L hF
  obtain ⟨hfr, h_witness_72, h_extra_bound_3, h_good_structure_bound⟩ := hF
  have norm_nonneg_z : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hT : 0 ≤ T := (norm_nonneg _).trans (h_witness_72.2.1 0 norm_nonneg_z)
  have hK2 : K ^ 2 = N * T ^ 2 := by
    rw [h_k_def_2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) hT
  have h_sphere_subset : sphere (0 : ℂ) 1 ⊆ closedBall (0 : ℂ) 1 := sphere_subset_closedBall
  have h_log_height_nonneg_3 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hfr z hz).1.1.1
  have h_matrix_identity_2 : ∀ z ∈ closedBall (0 : ℂ) 1, L z 0 ⬝ᵥ X z = 1 := fun z hz => by
    simpa using (hfr z hz).2 0 0
  have bound_monotone_exponent : ∀ z ∈ closedBall (0 : ℂ) 1, squared_norm_sum_main_multivariable_approximation (X z) ≤ N * T ^ 2 := fun z hz =>
    (variance_le_norm_sq _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h_witness_72.2.1 z hz) 2) (Nat.cast_nonneg _))
  have ideal_restriction_norm_bound : ∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ N * T ^ 2 * squared_norm_sum_main_multivariable_approximation (X z) := fun z hz => by
    refine (norm_sq_product_lower_bound _ _ (h_matrix_identity_2 z hz)).trans ?_
    refine mul_le_mul_of_nonneg_right ((variance_le_norm_sq _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ 0).trans (h_good_structure_bound.2.1 z hz)) 2) (Nat.cast_nonneg _)))
      (Finset.sum_nonneg fun _ _ => by positivity)
  have hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < squared_norm_sum_main_multivariable_approximation (X z) := fun z hz => by
    have := ideal_restriction_norm_bound z hz
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (sq_nonneg T)]
  obtain ⟨η, hη, h1⟩ := analytic_boundary_normalization_to_unit_norm hL h_witness_72.1 fun z hz => h_log_height_nonneg_3 z (h_sphere_subset hz)
  have exp_norm_squared_eq_one : ∀ z ∈ sphere (0 : ℂ) 1, ‖exp (η z)‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (X z) = 1 := fun z hz => by
    rw [← norm_sq_smul_norm_sq_properties_and_scaling]; exact h1 z hz
  have h_exp_bound_9 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exp (η z)‖ ≤ K := by
    refine max_modulus_principle_closed_ball (f := fun z => exp (η z)) (fun z hz => (hη z hz).cexp) fun z hz => ?_
    have h2 := exp_norm_squared_eq_one z hz
    have h3 := ideal_restriction_norm_bound z (h_sphere_subset hz)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hK two_ne_zero).1 ?_
    rw [hK2]
    by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_right hc (hpos z (h_sphere_subset hz))]
  have h_exp_norm_bounded : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exp (-η z)‖ ≤ K := by
    refine max_modulus_principle_closed_ball (f := fun z => exp (-η z)) (fun z hz => (hη z hz).neg.cexp) fun z hz => ?_
    have h2 := exp_norm_squared_eq_one z hz
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hK two_ne_zero).1 ?_
    rw [hK2, Complex.exp_neg, norm_inv, inv_pow]
    rw [inv_eq_of_mul_eq_one_left (by rw [mul_comm]; exact h2)]
    exact bound_monotone_exponent z (h_sphere_subset hz)
  have lift_zeros_mod_nilpotent := analytic_gauge_energy_decomposition hG h_witness_72.1 h_log_height_nonneg_3 hη h1
  have h_val_lt_one_16 : 0 ≤ ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ => by positivity
  have h_winding_nonneg : 0 ≤ winding_number_integral (fun z => exp (η z) • X z) :=
    setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (by unfold squared_norm_sum_main_multivariable_approximation; positivity) (by unfold squared_norm_sum_main_multivariable_approximation; positivity)
  have h_eval_ne_prob : winding_number_integral X ≤ E₀ := by
    have hint : IntegrableOn (fun z => ‖deriv X z‖ ^ 2) (ball (0 : ℂ) 1) :=
      continuous_on_implies_integrable_on (h_witness_72.1.deriv.continuousOn.norm.pow 2)
    calc winding_number_integral X ≤ ∫ z in ball (0 : ℂ) 1, ((N : ℝ) ^ 2 * T ^ 2) * ‖deriv X z‖ ^ 2 := by
          refine integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_ball fun z _ => ?_)
            (hint.const_mul _) (ae_restrict_of_forall_mem measurableSet_ball fun z hz => ?_)
          · exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
              (Finset.sum_nonneg fun _ _ => by positivity)
          · have hp := hpos z (ball_subset_closedBall hz)
            have hl := ideal_restriction_norm_bound z (ball_subset_closedBall hz)
            have hd := variance_le_norm_sq (deriv X z)
            rw [div_le_iff₀ hp]
            nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ N * ‖deriv X z‖ ^ 2)]
      _ = (N : ℝ) ^ 2 * T ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2 := integral_const_mul _ _
      _ ≤ (N : ℝ) ^ 2 * T ^ 2 * T := mul_le_mul_of_nonneg_left h_witness_72.2.2 (by positivity)
      _ = E₀ := by rw [h_disjoint_surj_2]; ring
  have hDE : ∫ z in ball (0 : ℂ) 1, ‖deriv η z‖ ^ 2 ≤ E₀ := by linarith
  have c1 : T ≤ T' := le_max_left _ _
  have c2 : K * T ≤ T' := (le_max_left _ _).trans (le_max_right _ _)
  have matrix_divisibility_implies_subspace_preservation : 2 * (T ^ 2 * (K ^ 2 * E₀) + K ^ 2 * T) ≤ T' :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have four_element_fin_vector : T + (K + 1) * T ≤ T' :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have shifted_cl_index : 2 * (T + 2 * (T ^ 2 * (K ^ 2 * E₀) + (K + 1) ^ 2 * T)) ≤ T' :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  let Q : (Fin (n + 1) → complex_vector_main_multivariable_approximation N) →L[ℂ] (Fin (n + 1) → complex_vector_main_multivariable_approximation N) :=
    (ContinuousLinearMap.single ℂ (fun _ : Fin (n + 1) => complex_vector_main_multivariable_approximation N) 0).comp (ContinuousLinearMap.proj 0)
  have h_q_exists_5 : ∀ v a, Q v a = if a = 0 then v 0 else 0 := fun v a => by
    by_cases ha : a = 0 <;> simp [Q, ha]
  have hQ : ‖Q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound Q zero_le_one fun v => by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun a => ?_
    rw [h_q_exists_5]
    split_ifs with ha
    · subst ha; exact norm_le_pi_norm v 0
    · simp
  have h_ball_bound_2 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ a b, (L z + (exp (-η z) - 1) • Q (L z)) a ⬝ᵥ
      (Fin.cons (exp (η z) • X z) (B z) : Fin (n + 1) → complex_vector_main_multivariable_approximation N) b = if a = b then 1 else 0 := by
    intro z hz a b
    have hd := (hfr z hz).2
    have e1 : exp (η z) * exp (-η z) = 1 := by rw [← Complex.exp_add]; simp
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · have h0 : L z 0 + (exp (-η z) - 1) • L z 0 = exp (-η z) • L z 0 := by rw [sub_smul, one_smul]; abel
      simp [h_q_exists_5, h0, smul_dotProduct, dotProduct_smul, h_matrix_identity_2 z hz, e1]
    · have := hd 0 j.succ
      simp [(Fin.succ_ne_zero j).symm] at this
      simp [h_q_exists_5, smul_dotProduct, this, (Fin.succ_ne_zero j).symm]
    · have := hd i.succ 0
      simp at this
      simp [h_q_exists_5, dotProduct_smul, this]
    · simpa [h_q_exists_5] using hd i.succ j.succ
  have hframe : ∀ z ∈ closedBall (0 : ℂ) 1,
      C.matrix_submodule_retraction (exp (η z) • X z) (Fin.cons (exp (η z) • X z) (B z)) := by
    intro z hz
    have hy := (hfr z hz).1
    have eval2_homogeneous_scaling_compatible_embedding_lifting := ((hC N n C).2.2 (X z) hy.1).1 (exp (η z)) (Complex.exp_ne_zero _)
    refine ⟨eval2_homogeneous_scaling_compatible_embedding_lifting.1, fun a => ?_, dual_derivations_linear_independent (h_ball_bound_2 z hz)⟩
    refine Fin.cases ?_ (fun i => ?_) a
    · intro j
      have := eval2_homogeneous_scaling_compatible_embedding_lifting.2 (X z) (by simpa using hy.2.1 0) j
      simp only [Fin.cons_zero] at this ⊢
      rw [dotProduct_smul, this, smul_zero]
    · simpa using eval2_homogeneous_scaling_compatible_embedding_lifting.2 _ (hy.2.1 i.succ)
  have hm1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖exp (-η z) - 1‖ ≤ K + 1 := fun z hz =>
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith [h_exp_norm_bounded z hz])
  have lattice_eq : AnalyticOnNhd ℂ (fun z => Q (L z)) (closedBall 0 1) := fun z hz =>
    (Q.analyticAt _).comp (h_good_structure_bound.1 z hz)
  have hc : AnalyticOnNhd ℂ (fun z => exp (-η z) - 1) (closedBall 0 1) := fun z hz =>
    (hη z hz).neg.cexp.sub analyticAt_const
  have hdc : ∫ z in ball (0 : ℂ) 1, ‖deriv (fun z => exp (-η z) - 1) z‖ ^ 2 ≤ K ^ 2 * E₀ := by
    simp only [deriv_sub_const]
    refine (exp_composition_deriv_bound (η := fun z => -η z) (fun z hz => (hη z hz).neg) h_exp_norm_bounded).trans ?_
    refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ hDE) (sq_nonneg K)
    congr 1; funext z; rw [show (fun z => -η z) = -η from rfl, deriv.neg, norm_neg]
  refine ⟨η, fun z => L z + (exp (-η z) - 1) • Q (L z), hη,
    ⟨fun z hz => ⟨hframe z hz, h_ball_bound_2 z hz⟩, ⟨fun z hz => (hη z hz).cexp.smul (h_witness_72.1 z hz), fun z hz => ?_, ?_⟩,
      ⟨h_extra_bound_3.1, fun z hz => (h_extra_bound_3.2.1 z hz).trans c1, h_extra_bound_3.2.2.trans c1⟩,
      ⟨fun z hz => (h_good_structure_bound.1 z hz).add ((hc z hz).smul (lattice_eq z hz)), fun z hz => ?_, ?_⟩⟩, h1, by linarith⟩
  · rw [norm_smul]
    exact (mul_le_mul (h_exp_bound_9 z hz) (h_witness_72.2.1 z hz) (norm_nonneg _) hK).trans c2
  · refine (deriv_sq_bound_scalar_product (fun z hz => (hη z hz).cexp) h_witness_72.1 h_exp_bound_9 h_witness_72.2.1 ?_ h_witness_72.2.2).trans matrix_divisibility_implies_subspace_preservation
    exact (exp_composition_deriv_bound hη h_exp_bound_9).trans (mul_le_mul_of_nonneg_left hDE (sq_nonneg K))
  · refine (norm_add_le _ _).trans (le_trans ?_ four_element_fin_vector)
    rw [norm_smul]
    gcongr
    · exact h_good_structure_bound.2.1 z hz
    · exact hm1 z hz
    · exact (Q.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans (h_good_structure_bound.2.1 z hz))
  · refine (deriv_sq_bound_sum h_good_structure_bound.1 (fun z hz => (hc z hz).smul (lattice_eq z hz)) h_good_structure_bound.2.2
      (deriv_sq_bound_scalar_product hc lattice_eq hm1 (fun z hz => (Q.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans (h_good_structure_bound.2.1 z hz))) hdc
        (deriv_sq_bound_composition Q hQ h_good_structure_bound.1 h_good_structure_bound.2.2))).trans shifted_cl_index

end bounded_height_framework.main_multivariable_approximation
