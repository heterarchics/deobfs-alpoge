import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework.main_multivariable_approximation.complex_derivative_regularity.analytic_bounded_derivative_properties

variable {N : ℕ}

theorem analytic_component_real {X : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} (hX : AnalyticAt ℂ X z) (i : Fin N) :
    AnalyticAt ℝ (fun t => X t i) z :=
  (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt (X z)).comp hX).restrictScalars

theorem analytic_conjugate_real {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => star (f t)) z :=
  (Complex.conjCLE.toContinuousLinearMap.analyticAt (f z)).comp hf

theorem analytic_real_part {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => (f t).re) z :=
  (Complex.reCLM.analyticAt (f z)).comp hf

theorem analytic_imaginary_part {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun t => (f t).im) z :=
  (Complex.imCLM.analyticAt (f z)).comp hf

theorem norm_sq_equals_sum_re_im_squared (v : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation v = ∑ i, ((v i).re ^ 2 + (v i).im ^ 2) := by
  unfold squared_norm_sum_main_multivariable_approximation; congr 1; ext i; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

theorem norm_sq_as_sum_star_mul (v : complex_vector_main_multivariable_approximation N) : (squared_norm_sum_main_multivariable_approximation v : ℂ) = star v ⬝ᵥ v := by
  unfold squared_norm_sum_main_multivariable_approximation; simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  congr 1; ext i; rw [Complex.star_def, Complex.conj_mul']; push_cast; ring

theorem analyticAt_norm_of_analytic {X : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} (hX : AnalyticAt ℂ X z) : AnalyticAt ℝ (fun t => squared_norm_sum_main_multivariable_approximation (X t)) z := by
  simp only [norm_sq_equals_sum_re_im_squared]
  have : (fun t => ∑ i, ((X t i).re ^ 2 + (X t i).im ^ 2)) = ∑ i, fun t => ((X t i).re ^ 2 + (X t i).im ^ 2) := by
    ext t; simp
  rw [this]
  exact Finset.analyticAt_sum _ fun i _ => ((analytic_real_part (analytic_component_real hX i)).pow 2).add ((analytic_imaginary_part (analytic_component_real hX i)).pow 2)

theorem analyticAt_inner_of_analytic {X V : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} (hX : AnalyticAt ℂ X z) (hV : AnalyticAt ℂ V z) :
    AnalyticAt ℝ (fun t => star (X t) ⬝ᵥ V t) z := by
  have : (fun t => star (X t) ⬝ᵥ V t) = ∑ i, fun t => star (X t i) * V t i := by
    ext t; simp [dotProduct]
  rw [this]
  exact Finset.analyticAt_sum _ fun i _ => (analytic_conjugate_real (analytic_component_real hX i)).mul (analytic_component_real hV i)

theorem norm_pos_on_sphere {v : complex_vector_main_multivariable_approximation N} (fatou_component : v ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation v := by
  unfold squared_norm_sum_main_multivariable_approximation
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact fatou_component (funext h)
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

def bounded_fderiv_at (f : ℂ → ℂ) (z : ℂ) (M : ℝ) : Prop := ∃ f' : ℂ →L[ℝ] ℂ, HasFDerivAt f f' z ∧ ‖f'‖ ≤ M

theorem bounded_fderiv_at.mul {f g : ℂ → ℂ} {z : ℂ} {Mf matrix_norm_nilpotence_and_rational_coefficients : ℝ} (hf : bounded_fderiv_at f z Mf) (hg : bounded_fderiv_at g z matrix_norm_nilpotence_and_rational_coefficients) :
    bounded_fderiv_at (fun t => f t * g t) z (‖f z‖ * matrix_norm_nilpotence_and_rational_coefficients + ‖g z‖ * Mf) := by
  obtain ⟨f', hf', reduction_map_nonvanishing_coefficient⟩ := hf
  obtain ⟨g', hg', good_subring_from_det_bound⟩ := hg
  refine ⟨f z • g' + g z • f', hf'.mul hg', ?_⟩
  calc ‖f z • g' + g z • f'‖ ≤ ‖f z • g'‖ + ‖g z • f'‖ := norm_add_le _ _
    _ ≤ ‖f z‖ * ‖g'‖ + ‖g z‖ * ‖f'‖ := add_le_add (norm_smul_le _ _) (norm_smul_le _ _)
    _ ≤ ‖f z‖ * matrix_norm_nilpotence_and_rational_coefficients + ‖g z‖ * Mf := by gcongr

theorem bounded_fderiv_at.conj {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : bounded_fderiv_at f z M) : bounded_fderiv_at (fun t => star (f t)) z M := by
  obtain ⟨f', hf', reduction_map_nonvanishing_coefficient⟩ := hf
  refine ⟨Complex.conjCLE.toContinuousLinearMap.comp f', ?_, ?_⟩
  · exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf'
  · refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg _) reduction_map_nonvanishing_coefficient) fun h => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      Complex.norm_conj]
    exact (f'.le_opNorm h).trans (by gcongr)

theorem bounded_fderiv_at.growth_bound_finset_sum {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ} {M : ι → ℝ} (hf : ∀ i ∈ s, bounded_fderiv_at (f i) z (M i)) :
    bounded_fderiv_at (fun t => ∑ i ∈ s, f i t) z (∑ i ∈ s, M i) := by
  choose f' hf' reduction_map_nonvanishing_coefficient using hf
  refine ⟨∑ i ∈ s.attach, f' i.1 i.2, ?_, ?_⟩
  · have := HasFDerivAt.sum (u := s.attach) (A := fun i => f i.1) (A' := fun i => f' i.1 i.2)
      (x := z) (fun i _ => hf' i.1 i.2)
    convert this using 1
    ext t; simp only [Finset.sum_apply]; exact (Finset.sum_attach s (fun i => f i t)).symm
  · calc ‖∑ i ∈ s.attach, f' i.1 i.2‖ ≤ ∑ i ∈ s.attach, ‖f' i.1 i.2‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s.attach, M i.1 := Finset.sum_le_sum fun i _ => reduction_map_nonvanishing_coefficient i.1 i.2
      _ = ∑ i ∈ s, M i := Finset.sum_attach s M


theorem bounded_fderiv_at.inv_2 {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : bounded_fderiv_at f z M) (h0 : f z ≠ 0) :
    bounded_fderiv_at (fun t => (f t)⁻¹) z (M / ‖f z‖ ^ 2) := by
  obtain ⟨f', hf', reduction_map_nonvanishing_coefficient⟩ := hf
  have hd := ((hasFDerivAt_inv h0).restrictScalars ℝ).comp z hf'
  refine ⟨_, hd, ?_⟩
  have hp : 0 < ‖f z‖ ^ 2 := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (le_trans (norm_nonneg _) reduction_map_nonvanishing_coefficient) hp.le) fun h => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, norm_smul, norm_neg, norm_inv, norm_pow]
  rw [div_mul_eq_mul_div, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right ((f'.le_opNorm h).trans (by gcongr)) hp.le

theorem bounded_fderiv_at.apply {X : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (i : Fin N) :
    bounded_fderiv_at (fun t => X t i) z ‖deriv X z‖ := by
  have h2 : HasDerivAt (fun t => X t i) (deriv X z i) z := hasDerivAt_pi.mp hX.hasDerivAt i
  refine ⟨_, h2.hasFDerivAt.restrictScalars ℝ, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, norm_smul]
  rw [mul_comm]; gcongr; exact norm_le_pi_norm (deriv X z) i

theorem bounded_fderiv_at.bounded_fderiv_at_real_imag_bound {f : ℂ → ℂ} {z : ℂ} {M : ℝ} (hf : bounded_fderiv_at f z M) : ‖pderiv_addMonoidHom f z 1‖ ≤ M ∧ ‖complex_holomorphic_derivative f z 1‖ ≤ M := by
  obtain ⟨f', hf', reduction_map_nonvanishing_coefficient⟩ := hf
  have h1 : ‖f' 1‖ ≤ M := (f'.le_opNorm 1).trans (by simpa using reduction_map_nonvanishing_coefficient)
  have h2 : ‖f' (I • (1 : ℂ))‖ ≤ M := (f'.le_opNorm _).trans (by simpa using reduction_map_nonvanishing_coefficient)
  unfold pderiv_addMonoidHom complex_holomorphic_derivative; rw [hf'.fderiv]
  constructor
  · rw [norm_div, Complex.norm_two]
    calc ‖f' 1 - I * f' (I • 1)‖ / 2 ≤ (‖f' 1‖ + ‖f' (I • 1)‖) / 2 := by
          gcongr; exact (norm_sub_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul])
      _ ≤ M := by linarith
  · rw [norm_div, Complex.norm_two]
    calc ‖f' 1 + I * f' (I • 1)‖ / 2 ≤ (‖f' 1‖ + ‖f' (I • 1)‖) / 2 := by
          gcongr; exact (norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul])
      _ ≤ M := by linarith

theorem bounded_fderiv_at.mono {f : ℂ → ℂ} {z : ℂ} {M M' : ℝ} (hf : bounded_fderiv_at f z M) (h : M ≤ M') : bounded_fderiv_at f z M' := by
  obtain ⟨f', hf', reduction_map_nonvanishing_coefficient⟩ := hf; exact ⟨f', hf', reduction_map_nonvanishing_coefficient.trans h⟩

theorem norm_squared_upper_bound_norm_integral_bounds_2 (v : complex_vector_main_multivariable_approximation N) : ‖v‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v := by
  have h0 : 0 ≤ squared_norm_sum_main_multivariable_approximation v := Finset.sum_nonneg fun i _ => by positivity
  have : ‖v‖ ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation v) ^ 2 := by gcongr
    _ = squared_norm_sum_main_multivariable_approximation v := Real.sq_sqrt h0

theorem bounded_fderiv_at.bounded_fderiv_at_dot_product {X V : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (hV : DifferentiableAt ℂ V z)
    {T : ℝ} (h_norm_le_t : ‖X z‖ ≤ T) (mem_v : ‖V z‖ ≤ T) :
    bounded_fderiv_at (fun t => ∑ i, star (X t i) * V t i) z (N * T * (‖deriv X z‖ + ‖deriv V z‖)) := by
  refine (bounded_fderiv_at.growth_bound_finset_sum Finset.univ fun i _ => (bounded_fderiv_at.apply hX i).conj.mul (bounded_fderiv_at.apply hV i)).mono ?_
  have : ∀ i ∈ Finset.univ, ‖star (X z i)‖ * ‖deriv V z‖ + ‖V z i‖ * ‖deriv X z‖ ≤
      T * (‖deriv X z‖ + ‖deriv V z‖) := by
    intro i _
    have a1 : ‖star (X z i)‖ ≤ T := by rw [norm_star]; exact (norm_le_pi_norm (X z) i).trans h_norm_le_t
    have a2 : ‖V z i‖ ≤ T := (norm_le_pi_norm (V z) i).trans mem_v
    nlinarith [norm_nonneg (deriv X z), norm_nonneg (deriv V z)]
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  simp [Finset.sum_const, Finset.card_univ]; ring

theorem inner_div_norm_sq_eq_sum_form (X V : ℂ → complex_vector_main_multivariable_approximation N) :
    (fun t => star (X t) ⬝ᵥ V t / (squared_norm_sum_main_multivariable_approximation (X t) : ℂ)) =
      fun t => (∑ i, star (X t i) * V t i) * (∑ i, star (X t i) * X t i)⁻¹ := by
  funext t; rw [norm_sq_as_sum_star_mul, div_eq_mul_inv]; rfl

theorem bounded_fderiv_at.bounded_fderiv_at_inner_div_norm_sq {X V : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} (hX : DifferentiableAt ℂ X z) (hV : DifferentiableAt ℂ V z)
    {T : ℝ} (h_norm_le_t : ‖X z‖ ≤ T) (mem_v : ‖V z‖ ≤ T) (h1 : 1 ≤ T * ‖X z‖) :
    bounded_fderiv_at (fun t => star (X t) ⬝ᵥ V t / (squared_norm_sum_main_multivariable_approximation (X t) : ℂ)) z
      ((2 * N ^ 2 * T ^ 7 + N * T ^ 3) * (‖deriv X z‖ + ‖deriv V z‖)) := by
  rw [inner_div_norm_sq_eq_sum_form]
  have hT : 0 < T := by
    by_contra h; push Not at h; nlinarith [norm_nonneg (X z)]
  have hρ : (∑ i, star (X z i) * X z i) = (squared_norm_sum_main_multivariable_approximation (X z) : ℂ) := by rw [norm_sq_as_sum_star_mul]; rfl
  have hn : 1 / T ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (X z) := by
    refine le_trans ?_ (norm_squared_upper_bound_norm_integral_bounds_2 _)
    rw [div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg (X z)]
  have hnp : 0 < squared_norm_sum_main_multivariable_approximation (X z) := lt_of_lt_of_le (by positivity) hn
  have rho_pow_pos : ‖∑ i, star (X z i) * X z i‖ = squared_norm_sum_main_multivariable_approximation (X z) := by
    rw [hρ, Complex.norm_real, Real.norm_of_nonneg hnp.le]
  have h_delta_bound_4 : (∑ i, star (X z i) * X z i) ≠ 0 := by
    intro h; rw [h, norm_zero] at rho_pow_pos; linarith
  have hu := bounded_fderiv_at.bounded_fderiv_at_dot_product hX hV h_norm_le_t mem_v
  have hr := (bounded_fderiv_at.bounded_fderiv_at_dot_product hX hX h_norm_le_t h_norm_le_t).inv_2 h_delta_bound_4
  refine (hu.mul hr).mono ?_
  rw [rho_pow_pos, norm_inv, rho_pow_pos]
  have h_product_bound_4 : ‖∑ i, star (X z i) * V z i‖ ≤ N * T ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i ∈ Finset.univ, ‖star (X z i) * V z i‖ ≤ T ^ 2 := by
      intro i _
      rw [norm_mul, norm_star, sq]
      exact mul_le_mul ((norm_le_pi_norm (X z) i).trans h_norm_le_t) ((norm_le_pi_norm (V z) i).trans mem_v)
        (norm_nonneg _) hT.le
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ]
  set a := ‖deriv X z‖
  set b := ‖deriv V z‖
  set ρ := squared_norm_sum_main_multivariable_approximation (X z)
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hinv : ρ⁻¹ ≤ T ^ 2 := by
    rw [inv_le_comm₀ hnp (by positivity)]; simpa using hn
  have h_inv_sq_le_b_sq : (ρ ^ 2)⁻¹ ≤ T ^ 4 := by
    rw [← inv_pow]; calc (ρ⁻¹) ^ 2 ≤ (T ^ 2) ^ 2 := by gcongr
      _ = T ^ 4 := by ring
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have e1 : ‖∑ i, star (X z i) * V z i‖ * (N * T * (a + a) / ρ ^ 2) ≤ N * T ^ 2 * (N * T * (2 * a) * T ^ 4) := by
    rw [div_eq_mul_inv]
    have : N * T * (a + a) * (ρ ^ 2)⁻¹ ≤ N * T * (2 * a) * T ^ 4 := by
      rw [two_mul]; exact mul_le_mul_of_nonneg_left h_inv_sq_le_b_sq (by positivity)
    exact mul_le_mul h_product_bound_4 this (by positivity) (by positivity)
  have e2 : ρ⁻¹ * (N * T * (a + b)) ≤ T ^ 2 * (N * T * (a + b)) :=
    mul_le_mul_of_nonneg_right hinv (by positivity)
  calc _ ≤ N * T ^ 2 * (N * T * (2 * a) * T ^ 4) + T ^ 2 * (N * T * (a + b)) := add_le_add e1 e2
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hN hN) (pow_nonneg hT.le 7), mul_nonneg hN (pow_nonneg hT.le 3)]


theorem integrable_deriv_norm_sq_on_ball {X : ℂ → complex_vector_main_multivariable_approximation N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv X z‖ ^ 2) (ball (0 : ℂ) 1) :=
  (((hX.deriv.continuousOn).norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    ball_subset_closedBall

theorem uniform_bound_on_unit_ball_integrals (N : ℕ) (T : ℝ) : ∃ C, ∀ (X V : ℂ → complex_vector_main_multivariable_approximation N), analytic_bounded_on_unit_ball T X → analytic_bounded_on_unit_ball T V →
    (∀ z ∈ closedBall (0 : ℂ) 1, 1 ≤ T * ‖X z‖) →
    ∫ z in ball (0 : ℂ) 1, ‖pderiv_addMonoidHom (fun t => star (X t) ⬝ᵥ V t / squared_norm_sum_main_multivariable_approximation (X t)) z 1‖ ^ 2 ≤ C ∧
    ∫ z in ball (0 : ℂ) 1, ‖complex_holomorphic_derivative (fun t => star (X t) ⬝ᵥ V t / squared_norm_sum_main_multivariable_approximation (X t)) z 1‖ ^ 2 ≤ C := by
  set K : ℝ := 2 * N ^ 2 * T ^ 7 + N * T ^ 3
  refine ⟨2 * K ^ 2 * (T + T), fun X V hX hV h1 => ?_⟩
  have existence_special_eigenvector : ∀ z ∈ ball (0 : ℂ) 1,
      ‖pderiv_addMonoidHom (fun t => star (X t) ⬝ᵥ V t / squared_norm_sum_main_multivariable_approximation (X t)) z 1‖ ^ 2 ≤
        2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) ∧
      ‖complex_holomorphic_derivative (fun t => star (X t) ⬝ᵥ V t / squared_norm_sum_main_multivariable_approximation (X t)) z 1‖ ^ 2 ≤
        2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have hb := (bounded_fderiv_at.bounded_fderiv_at_inner_div_norm_sq ((hX.1 z hz').differentiableAt) ((hV.1 z hz').differentiableAt) (hX.2.1 z hz')
      (hV.2.1 z hz') (h1 z hz')).bounded_fderiv_at_real_imag_bound
    have key : ∀ w : ℝ, 0 ≤ w → w ≤ K * (‖deriv X z‖ + ‖deriv V z‖) →
        w ^ 2 ≤ 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) := by
      intro w hw hwK
      have hK : w ^ 2 ≤ (K * (‖deriv X z‖ + ‖deriv V z‖)) ^ 2 := pow_le_pow_left₀ hw hwK 2
      nlinarith [sq_nonneg (K * (‖deriv X z‖ - ‖deriv V z‖))]
    exact ⟨key _ (norm_nonneg _) hb.1, key _ (norm_nonneg _) hb.2⟩
  have hint : Integrable (fun z => 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2))
      (volume.restrict (ball (0 : ℂ) 1)) :=
    ((integrable_deriv_norm_sq_on_ball hX.1).add (integrable_deriv_norm_sq_on_ball hV.1)).const_mul _
  have complex_sign_to_zmod2 : ∫ z in ball (0 : ℂ) 1, 2 * K ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv V z‖ ^ 2) ≤ 2 * K ^ 2 * (T + T) := by
    rw [integral_const_mul, integral_add (integrable_deriv_norm_sq_on_ball hX.1) (integrable_deriv_norm_sq_on_ball hV.1)]
    exact mul_le_mul_of_nonneg_left (add_le_add hX.2.2 hV.2.2) (by positivity)
  constructor
  · refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) hint ?_) complex_sign_to_zmod2
    exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => (existence_special_eigenvector z hz).1)
  · refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) hint ?_) complex_sign_to_zmod2
    exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => (existence_special_eigenvector z hz).2)


theorem analyticity_of_derived_functions {X V : ℂ → complex_vector_main_multivariable_approximation N} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (h_log_height_nonneg_3 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0) :
    AnalyticOnNhd ℝ (fun t => star (X t) ⬝ᵥ V t / squared_norm_sum_main_multivariable_approximation (X t)) (closedBall 0 1) ∧
    AnalyticOnNhd ℝ (fun t => normalized_schur_complement (X t) (V t)) (closedBall 0 1) ∧
    AnalyticOnNhd ℝ (fun t => Real.log (squared_norm_sum_main_multivariable_approximation (X t))) (closedBall 0 1) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hn := norm_pos_on_sphere (h_log_height_nonneg_3 z hz)
    exact (analyticAt_inner_of_analytic (hX z hz) (hV z hz)).div ((Complex.ofRealCLM.analyticAt _).comp (analyticAt_norm_of_analytic (hX z hz)))
      (by exact_mod_cast hn.ne')
  · have hn := norm_pos_on_sphere (h_log_height_nonneg_3 z hz)
    have he : (fun t => normalized_schur_complement (X t) (V t)) = fun t => (squared_norm_sum_main_multivariable_approximation (X t) * squared_norm_sum_main_multivariable_approximation (V t) -
        ((star (X t) ⬝ᵥ V t).re ^ 2 + (star (X t) ⬝ᵥ V t).im ^ 2)) / squared_norm_sum_main_multivariable_approximation (X t) ^ 2 := by
      funext t; unfold normalized_schur_complement; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [he]
    have hd := analyticAt_inner_of_analytic (hX z hz) (hV z hz)
    exact (((analyticAt_norm_of_analytic (hX z hz)).mul (analyticAt_norm_of_analytic (hV z hz))).sub (((analytic_real_part hd).pow 2).add ((analytic_imaginary_part hd).pow 2))).div
      ((analyticAt_norm_of_analytic (hX z hz)).pow 2) (by positivity)
  · exact AnalyticAt.comp (g := Real.log) (f := fun t => squared_norm_sum_main_multivariable_approximation (X t)) (analyticAt_log (norm_pos_on_sphere (h_log_height_nonneg_3 z hz)))
      (analyticAt_norm_of_analytic (hX z hz))

end bounded_height_framework.main_multivariable_approximation.complex_derivative_regularity.analytic_bounded_derivative_properties
