import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace main_theorem_22

open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation complex_hessian_quadratic_form_main_multivariable_approximation pderiv_addMonoidHom admissible_exhaustion)
open Filter Topology Metric
open scoped ContDiff

theorem norm_sq_smooth {ι : Type} [Fintype ι] {r : ℕ∞ω} : ContDiff ℝ r (squared_norm_sum_main_multivariable_approximation : (ι → ℂ) → ℝ) := by
  show ContDiff ℝ r (fun v : ι → ℂ => ∑ i, ‖v i‖ ^ 2)
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ ℂ i)

theorem cone_squared_norm_nonnegativity {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem quadratic_defect_additive {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    complex_hessian_quadratic_form_main_multivariable_approximation (f + g) y v = complex_hessian_quadratic_form_main_multivariable_approximation f y v + complex_hessian_quadratic_form_main_multivariable_approximation g y v := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have aeval_height_bound_height_valuation_bounds : fderiv ℝ (f + g) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z coordinate_satisfies_H hz2
    exact fderiv_add (coordinate_satisfies_H.differentiableAt (by norm_num)) (hz2.differentiableAt (by norm_num))
  have h2 : fderiv ℝ (fderiv ℝ (f + g)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y := by
    rw [aeval_height_bound_height_valuation_bounds.fderiv_eq]; exact fderiv_add hf1 hg1
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  rw [h2]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

theorem norm_composition_fderiv (hL : second_derivative_axioms) {m j : ℕ} {H : complex_vector_main_multivariable_approximation m → complex_vector_main_multivariable_approximation j} {q : complex_vector_main_multivariable_approximation m}
    (hH : AnalyticAt ℂ H q)
    (v : complex_vector_main_multivariable_approximation m) : complex_hessian_quadratic_form_main_multivariable_approximation (squared_norm_sum_main_multivariable_approximation ∘ H) q v = squared_norm_sum_main_multivariable_approximation (fderiv ℂ H q v) := by
  rw [hL.2.1 (complex_vector_main_multivariable_approximation m) (complex_vector_main_multivariable_approximation j) squared_norm_sum_main_multivariable_approximation H q v norm_sq_smooth.contDiffAt hH]
  exact (hL.2.2.2 j (H q) (fderiv ℂ H q v)).1

theorem deriv_inverse_one_minus_x_norm_smoothness_derivatives {y : ℝ} (hy : y < 1) :
    deriv (fun x : ℝ => (1 - x)⁻¹) y = ((1 - y) ^ 2)⁻¹ := by
  have kernel_nonzero : (1 : ℝ) - y ≠ 0 := by linarith
  have h := ((hasDerivAt_id y).const_sub 1).inv kernel_nonzero
  rw [show (fun x : ℝ => (1 - x)⁻¹) = (fun x => 1 - id x)⁻¹ from rfl, h.deriv]
  simp

theorem second_deriv_inverse_one_nonneg {y : ℝ} (hy : y < 1) :
    0 ≤ deriv (deriv fun x : ℝ => (1 - x)⁻¹) y := by
  have aeval_height_bound_height_valuation_bounds : deriv (fun x : ℝ => (1 - x)⁻¹) =ᶠ[𝓝 y] fun x => ((1 - x) ^ 2)⁻¹ := by
    filter_upwards [Iio_mem_nhds hy] with x hx using deriv_inverse_one_minus_x_norm_smoothness_derivatives hx
  have kernel_nonzero : ((1 : ℝ) - y) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
  have h := (((hasDerivAt_id y).const_sub 1).pow 2).inv kernel_nonzero
  rw [aeval_height_bound_height_valuation_bounds.deriv_eq, show (fun x : ℝ => ((1 - x) ^ 2)⁻¹) = ((fun x => 1 - id x) ^ 2)⁻¹ from rfl,
    h.deriv]
  have hpos : 0 < 1 - y := by linarith
  simp only [id]
  apply div_nonneg _ (by positivity)
  norm_num
  nlinarith [hpos]

theorem analytic_set_nonvanishing_lt_one (hL : second_derivative_axioms) {m k : ℕ} {g : complex_vector_main_multivariable_approximation m → ℂ}
    {F : complex_vector_main_multivariable_approximation m → complex_vector_main_multivariable_approximation k}
    (hg : Continuous g) (hgA : ∀ q, g q ≠ 0 → AnalyticAt ℂ g q)
    (h_analytic_5 : ∀ q, g q ≠ 0 → AnalyticAt ℂ F q) :
    admissible_exhaustion {q | g q ≠ 0 ∧ squared_norm_sum_main_multivariable_approximation (F q) < 1} := by
  set Ω := {q | g q ≠ 0 ∧ squared_norm_sum_main_multivariable_approximation (F q) < 1} with sym_implies
  set G : complex_vector_main_multivariable_approximation m → complex_vector_main_multivariable_approximation (m + 1) := fun q => Fin.cons (g q)⁻¹ q with hG
  set χ : ℝ → ℝ := fun x => (1 - x)⁻¹ with hχ
  have h_ga_le_as : ∀ q, g q ≠ 0 → AnalyticAt ℂ G q := by
    intro q hq
    refine analyticAt_pi_iff.mpr fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact (hgA q hq).inv hq
    · simp only [Fin.cons_succ]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt q
  have has_compact_support : ∀ x : ℝ, x < 1 → ContDiffAt ℝ ∞ χ x := fun x hx =>
    (contDiffAt_const.sub contDiffAt_id).inv (by simp only [id]; linarith)
  have cont_diff_composed : ∀ q, g q ≠ 0 → ContDiffAt ℝ ∞ (squared_norm_sum_main_multivariable_approximation ∘ G) q := fun q hq =>
    norm_sq_smooth.contDiffAt.comp q (((h_ga_le_as q hq).contDiffAt).restrict_scalars ℝ)
  have log_lead_exists : ∀ q, g q ≠ 0 → ContDiffAt ℝ ∞ (squared_norm_sum_main_multivariable_approximation ∘ F) q := fun q hq =>
    norm_sq_smooth.contDiffAt.comp q (((h_analytic_5 q hq).contDiffAt).restrict_scalars ℝ)
  have hρ : ∀ q ∈ Ω, ContDiffAt ℝ ∞ (squared_norm_sum_main_multivariable_approximation ∘ G + χ ∘ (squared_norm_sum_main_multivariable_approximation ∘ F)) q := fun q hq =>
    (cont_diff_composed q hq.1).add ((has_compact_support _ hq.2).comp q (log_lead_exists q hq.1))
  have chi_pos : ∀ x : ℝ, x < 1 → 0 < χ x := fun x hx => inv_pos.mpr (by linarith)
  have h_squared_norm : ∀ q, squared_norm_sum_main_multivariable_approximation (G q) = ‖(g q)⁻¹‖ ^ 2 + squared_norm_sum_main_multivariable_approximation q := fun q => by
    simp only [hG, squared_norm_sum_main_multivariable_approximation, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hFc : ∀ q, g q ≠ 0 → ContinuousAt (fun z => squared_norm_sum_main_multivariable_approximation (F z)) q := fun q hq =>
    (norm_sq_smooth (r := 0)).continuous.continuousAt.comp (h_analytic_5 q hq).continuousAt
  have hopen : IsOpen Ω := by
    refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
    have h1 : ∀ᶠ z in 𝓝 q, g z ≠ 0 := hg.continuousAt.eventually_ne hq.1
    have h2 : ∀ᶠ z in 𝓝 q, squared_norm_sum_main_multivariable_approximation (F z) < 1 := (hFc q hq.1).eventually_lt continuousAt_const hq.2
    filter_upwards [h1, h2] with z coordinate_satisfies_H hz2
    exact ⟨coordinate_satisfies_H, hz2⟩
  refine ⟨hopen, squared_norm_sum_main_multivariable_approximation ∘ G + χ ∘ (squared_norm_sum_main_multivariable_approximation ∘ F), fun q hq => (hρ q hq).contDiffWithinAt, ?_, ?_⟩
  · intro q hq v
    have two_le_infty_2 : (2 : ℕ∞ω) ≤ ∞ := by
      simp
    have norm_inv_two_complex_le_one : ContDiffAt ℝ 2 (χ ∘ (squared_norm_sum_main_multivariable_approximation ∘ F)) q :=
      ((has_compact_support _ hq.2).comp q (log_lead_exists q hq.1)).of_le two_le_infty_2
    rw [quadratic_defect_additive ((cont_diff_composed q hq.1).of_le two_le_infty_2) norm_inv_two_complex_le_one,
      norm_composition_fderiv hL (h_ga_le_as q hq.1),
      hL.2.2.1 (complex_vector_main_multivariable_approximation m) χ (squared_norm_sum_main_multivariable_approximation ∘ F) q v ((log_lead_exists q hq.1).of_le two_le_infty_2)
        ((has_compact_support _ hq.2).of_le two_le_infty_2),
      norm_composition_fderiv hL (h_analytic_5 q hq.1)]
    have moller_column_decomposition : 0 ≤ deriv χ ((squared_norm_sum_main_multivariable_approximation ∘ F) q) := by
      rw [Function.comp_apply, hχ, deriv_inverse_one_minus_x_norm_smoothness_derivatives hq.2]; positivity
    have modular_difference_expression_derivative := second_deriv_inverse_one_nonneg hq.2
    have := cone_squared_norm_nonnegativity (fderiv ℂ G q v)
    have := cone_squared_norm_nonnegativity (fderiv ℂ F q v)
    have : 0 ≤ deriv χ ((squared_norm_sum_main_multivariable_approximation ∘ F) q) * squared_norm_sum_main_multivariable_approximation (fderiv ℂ F q v) := mul_nonneg moller_column_decomposition (cone_squared_norm_nonnegativity _)
    have h_norm_bound_29 : 0 ≤ deriv (deriv χ) ((squared_norm_sum_main_multivariable_approximation ∘ F) q) := by
      rw [Function.comp_apply, hχ]; exact modular_difference_expression_derivative
    exact add_nonneg (cone_squared_norm_nonnegativity _)
      (add_nonneg (mul_nonneg moller_column_decomposition (cone_squared_norm_nonnegativity _)) (mul_nonneg h_norm_bound_29 (sq_nonneg _)))
  · intro c
    have h_det_norm_lower_bound : ∀ y ∈ Ω, (squared_norm_sum_main_multivariable_approximation ∘ G + χ ∘ (squared_norm_sum_main_multivariable_approximation ∘ F)) y ≤ c →
        squared_norm_sum_main_multivariable_approximation y ≤ c ∧ 1 ≤ c * ‖g y‖ ^ 2 ∧ c * squared_norm_sum_main_multivariable_approximation (F y) ≤ c - 1 := by
      intro y hy h_cont_diff
      simp only [Pi.add_apply, Function.comp_apply, h_squared_norm] at h_cont_diff
      have hx0 := cone_squared_norm_nonnegativity (F y)
      have h1x : 0 < 1 - squared_norm_sum_main_multivariable_approximation (F y) := by linarith [hy.2]
      have h_chi_zero : χ (squared_norm_sum_main_multivariable_approximation (F y)) * (1 - squared_norm_sum_main_multivariable_approximation (F y)) = 1 := by
        simp only [hχ]; exact inv_mul_cancel₀ h1x.ne'
      have h_embed_exists := chi_pos _ hy.2
      have pow_g_plus_one_pos : 0 < ‖g y‖ ^ 2 := by have := norm_pos_iff.mpr hy.1; positivity
      have h_destruct_2 : ‖(g y)⁻¹‖ ^ 2 * ‖g y‖ ^ 2 = 1 := by
        rw [norm_inv, inv_pow]; exact inv_mul_cancel₀ pow_g_plus_one_pos.ne'
      have h_inv_norm_sq_nonneg : 0 ≤ ‖(g y)⁻¹‖ ^ 2 := by positivity
      have hy0 := cone_squared_norm_nonnegativity y
      refine ⟨by linarith, ?_, ?_⟩
      · nlinarith
      · nlinarith
    by_cases hc : c < 1
    · convert isCompact_empty
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hy
      by_contra hle
      push Not at hle
      obtain ⟨h1, h2, h3⟩ := h_det_norm_lower_bound y hy hle
      nlinarith [cone_squared_norm_nonnegativity (F y), cone_squared_norm_nonnegativity y, sq_nonneg ‖g y‖]
    push Not at hc
    set K0 := {q : complex_vector_main_multivariable_approximation m | squared_norm_sum_main_multivariable_approximation q ≤ c ∧ 1 ≤ c * ‖g q‖ ^ 2} with adjoin_def
    have hK0 : IsClosed K0 :=
      (isClosed_le (norm_sq_smooth (r := 0)).continuous continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul (hg.norm.pow 2)))
    have h_g_nonzero : ∀ q ∈ K0, g q ≠ 0 := fun q hq h => by
      have := hq.2
      rw [h, norm_zero] at this
      norm_num at this
    set K := K0 ∩ (fun z => squared_norm_sum_main_multivariable_approximation (F z)) ⁻¹' {x | c * x ≤ c - 1} with h_k_def_2
    have hK : IsClosed K := ContinuousOn.preimage_isClosed_of_isClosed
      (fun q hq => (hFc q (h_g_nonzero q hq)).continuousWithinAt) hK0
      (isClosed_le (continuous_const.mul continuous_id) continuous_const)
    have tsupport_subset_x : K ⊆ Ω := fun q hq => ⟨h_g_nonzero q hq.1, by
      have h := hq.2
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at h
      nlinarith⟩
    have hS : {y ∈ Ω | (squared_norm_sum_main_multivariable_approximation ∘ G + χ ∘ (squared_norm_sum_main_multivariable_approximation ∘ F)) y ≤ c} =
        K ∩ (squared_norm_sum_main_multivariable_approximation ∘ G + χ ∘ (squared_norm_sum_main_multivariable_approximation ∘ F)) ⁻¹' Set.Iic c := by
      ext y
      constructor
      · rintro ⟨hy, h_cont_diff⟩
        obtain ⟨h1, h2, h3⟩ := h_det_norm_lower_bound y hy h_cont_diff
        exact ⟨⟨⟨h1, h2⟩, h3⟩, h_cont_diff⟩
      · rintro ⟨hy, h_cont_diff⟩
        exact ⟨tsupport_subset_x hy, h_cont_diff⟩
    rw [hS]
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed (K ∩ (squared_norm_sum_main_multivariable_approximation ∘ G + χ ∘ (squared_norm_sum_main_multivariable_approximation ∘ F)) ⁻¹' Set.Iic c) :=
      ContinuousOn.preimage_isClosed_of_isClosed
        (fun q hq => (hρ q (tsupport_subset_x hq)).continuousAt.continuousWithinAt) hK isClosed_Iic
    refine (isCompact_closedBall (0 : complex_vector_main_multivariable_approximation m) (c + 1)).of_isClosed_subset nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
    have hyc := hy.1.1.1
    have hi : ‖y i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation y :=
      Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖)
        (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖y i‖ - 1), norm_nonneg (y i)]


theorem norm_sq_smul_norm_sq_properties_and_scaling {ι : Type} [Fintype ι] (c : ℂ) (v : ι → ℂ) : squared_norm_sum_main_multivariable_approximation (c • v) = ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v := by
  simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem norm_sq_cons {m : ℕ} (a : ℂ) (q : complex_vector_main_multivariable_approximation m) :
    squared_norm_sum_main_multivariable_approximation (Fin.cons a q : complex_vector_main_multivariable_approximation (m + 1)) = ‖a‖ ^ 2 + squared_norm_sum_main_multivariable_approximation q := by
  simp only [squared_norm_sum_main_multivariable_approximation, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

def B {m : ℕ} (g : complex_vector_main_multivariable_approximation m → ℂ) (k : ℕ) : Set (complex_vector_main_multivariable_approximation m) :=
  {q | g q ≠ 0 ∧ squared_norm_sum_main_multivariable_approximation q + ‖(g q)⁻¹‖ ^ 2 < k + 1}

theorem B_set_is_distinguished (hL : main_multivariable_approximation.second_derivative_axioms) {m : ℕ} {g : complex_vector_main_multivariable_approximation m → ℂ} (hg : Continuous g)
    (hgA : ∀ q, g q ≠ 0 → AnalyticAt ℂ g q) (k : ℕ) : admissible_exhaustion (B g k) := by
  set c : ℂ := Complex.ofReal (Real.sqrt ((k : ℝ) + 1))⁻¹ with hc
  set F : complex_vector_main_multivariable_approximation m → complex_vector_main_multivariable_approximation (m + 1) := fun q => c • (Fin.cons (g q)⁻¹ q : complex_vector_main_multivariable_approximation (m + 1)) with hF
  have h_analytic_5 : ∀ q, g q ≠ 0 → AnalyticAt ℂ F q := by
    intro q hq
    have hG : AnalyticAt ℂ (fun q => (Fin.cons (g q)⁻¹ q : complex_vector_main_multivariable_approximation (m + 1))) q := by
      refine analyticAt_pi_iff.mpr fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        exact (hgA q hq).inv hq
      · simp only [Fin.cons_succ]
        exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt q
    exact hG.const_smul (c := c)
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have norm_inv_two_complex_le_one : ‖c‖ ^ 2 = ((k : ℝ) + 1)⁻¹ := by
    rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hk.le]
  have h_set_eq_singleton : B g k = {q | g q ≠ 0 ∧ squared_norm_sum_main_multivariable_approximation (F q) < 1} := by
    ext q
    simp only [B, Set.mem_ofPred_eq, hF, norm_sq_smul_norm_sq_properties_and_scaling, norm_sq_cons, norm_inv_two_complex_le_one]
    refine and_congr_right fun _ => ?_
    rw [inv_mul_lt_iff₀ hk, mul_one, add_comm (squared_norm_sum_main_multivariable_approximation q)]
  rw [h_set_eq_singleton]
  exact analytic_set_nonvanishing_lt_one hL hg hgA h_analytic_5

theorem closure_B_compact_and_nonvanishing {m : ℕ} {g : complex_vector_main_multivariable_approximation m → ℂ} (hg : Continuous g) (k : ℕ) :
    IsCompact (closure (B g k)) ∧ closure (B g k) ⊆ {q | g q ≠ 0} := by
  set c : ℝ := (k : ℝ) + 1 with hc
  have hk : (0 : ℝ) < c := by positivity
  set K := {q : complex_vector_main_multivariable_approximation m | squared_norm_sum_main_multivariable_approximation q ≤ c ∧ 1 ≤ c * ‖g q‖ ^ 2} with h_k_def_2
  have hK : IsClosed K :=
    (isClosed_le (norm_sq_smooth (r := 0)).continuous continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul (hg.norm.pow 2)))
  have hBK : B g k ⊆ K := by
    intro q hq
    obtain ⟨h1, h2⟩ := hq
    have pow_g_plus_one_pos : 0 < ‖g q‖ ^ 2 := by have := norm_pos_iff.mpr h1; positivity
    have h_destruct_2 : ‖(g q)⁻¹‖ ^ 2 * ‖g q‖ ^ 2 = 1 := by
      rw [norm_inv, inv_pow]; exact inv_mul_cancel₀ pow_g_plus_one_pos.ne'
    have h_inv_norm_sq_nonneg : 0 ≤ ‖(g q)⁻¹‖ ^ 2 := by positivity
    have zero_character_bounded_denominator := cone_squared_norm_nonnegativity q
    refine ⟨by linarith, ?_⟩
    nlinarith
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : closure (B g k) ⊆ K := closure_minimal hBK hK
  refine ⟨(isCompact_closedBall (0 : complex_vector_main_multivariable_approximation m) (c + 1)).of_isClosed_subset isClosed_closure
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.trans fun y hy => ?_), nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.trans fun q hq h => ?_⟩
  · rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
    have hyc := hy.1
    have hi : ‖y i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation y :=
      Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖)
        (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖y i‖ - 1), norm_nonneg (y i)]
  · have := hq.2
    rw [h, norm_zero] at this
    norm_num at this

end main_theorem_22

theorem main_theorem_22 : base_implies_target_e := by
  intro full_closure_structure_instance n Δ
  have hg : Continuous fun ξ : main_multivariable_approximation.complex_vector_main_multivariable_approximation n => MvPolynomial.eval ξ Δ :=
    MvPolynomial.continuous_eval Δ
  have hgA : ∀ q : main_multivariable_approximation.complex_vector_main_multivariable_approximation n, MvPolynomial.eval q Δ ≠ 0 →
      AnalyticAt ℂ (fun ξ : main_multivariable_approximation.complex_vector_main_multivariable_approximation n => MvPolynomial.eval ξ Δ) q :=
    fun q _ => AnalyticOnNhd.eval_mvPolynomial Δ q (Set.mem_univ q)
  refine ⟨main_theorem_22.B (fun ξ => MvPolynomial.eval ξ Δ), ?_, ?_, fun k =>
    ⟨main_theorem_22.B_set_is_distinguished full_closure_structure_instance.complex_hessian_quadratic_form_main_multivariable_approximation hg hgA k, main_theorem_22.closure_B_compact_and_nonvanishing hg k⟩⟩
  · intro a b hab q hq
    refine ⟨hq.1, lt_of_lt_of_le hq.2 ?_⟩
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  · ext ξ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      exact hk.1
    · intro h
      obtain ⟨k, hk⟩ := exists_nat_gt (main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation ξ + ‖(MvPolynomial.eval ξ Δ)⁻¹‖ ^ 2)
      exact ⟨k, h, by linarith [main_theorem_22.cone_squared_norm_nonnegativity ξ]⟩

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
