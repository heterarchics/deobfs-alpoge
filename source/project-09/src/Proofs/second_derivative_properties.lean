import Proofs.subharmonic_viscosity

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.second_derivative_properties

open bounded_height_framework.main_multivariable_approximation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma cont_diff_two_implies_eventually_differentiable {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) :
    ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
  (hf.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by norm_num)

private lemma cont_diff_two_implies_fderiv_differentiable {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) :
    DifferentiableAt ℝ (fderiv ℝ f) y :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

private lemma fderiv_fderiv_add {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    fderiv ℝ (fderiv ℝ (f + g)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y := by
  have h : fderiv ℝ (f + g) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [cont_diff_two_implies_eventually_differentiable hf, cont_diff_two_implies_eventually_differentiable hg] with z hfz h_cond
    exact fderiv_add hfz h_cond
  rw [h.fderiv_eq]
  exact fderiv_add (cont_diff_two_implies_fderiv_differentiable hf) (cont_diff_two_implies_fderiv_differentiable hg)

private lemma fderiv_fderiv_sub {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    fderiv ℝ (fderiv ℝ (f - g)) y = fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ g) y := by
  have h : fderiv ℝ (f - g) =ᶠ[𝓝 y] fderiv ℝ f - fderiv ℝ g := by
    filter_upwards [cont_diff_two_implies_eventually_differentiable hf, cont_diff_two_implies_eventually_differentiable hg] with z hfz h_cond
    exact fderiv_sub hfz h_cond
  rw [h.fderiv_eq]
  exact fderiv_sub (cont_diff_two_implies_fderiv_differentiable hf) (cont_diff_two_implies_fderiv_differentiable hg)

theorem hessian_additive {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    complex_hessian_quadratic_form_main_multivariable_approximation (f + g) y v = complex_hessian_quadratic_form_main_multivariable_approximation f y v + complex_hessian_quadratic_form_main_multivariable_approximation g y v := by
  simp only [complex_hessian_quadratic_form_main_multivariable_approximation, fderiv_fderiv_add hf hg]
  simp
  ring

private lemma sub_linearity {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    complex_hessian_quadratic_form_main_multivariable_approximation (f - g) y v = complex_hessian_quadratic_form_main_multivariable_approximation f y v - complex_hessian_quadratic_form_main_multivariable_approximation g y v := by
  simp only [complex_hessian_quadratic_form_main_multivariable_approximation, fderiv_fderiv_sub hf hg]
  simp
  ring

theorem hessian_scalar_mul {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (c : ℝ) (v : E) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => c * f z) y v = c * complex_hessian_quadratic_form_main_multivariable_approximation f y v := by
  have h : fderiv ℝ (fun z => c * f z) =ᶠ[𝓝 y] fun z => c • fderiv ℝ f z := by
    filter_upwards [cont_diff_two_implies_eventually_differentiable hf] with z hz
    exact fderiv_const_mul hz c
  have h2 : fderiv ℝ (fun z => c • fderiv ℝ f z) y = c • fderiv ℝ (fderiv ℝ f) y :=
    fderiv_const_smul (cont_diff_two_implies_fderiv_differentiable hf) c
  simp only [complex_hessian_quadratic_form_main_multivariable_approximation, h.fderiv_eq, h2]
  simp
  ring

private lemma local_min_second_derivative_nonneg {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y)
    (hm : IsLocalMin f y) (u : E) : 0 ≤ fderiv ℝ (fderiv ℝ f) y u u := by
  by_contra hneg
  rw [not_le] at hneg
  set L := fderiv ℝ (fderiv ℝ f) y
  set g : ℝ → ℝ := fun t => fderiv ℝ f (y + t • u) u with hg
  have has_deriv_at_smul_single : ∀ x : ℝ, HasDerivAt (fun t : ℝ => y + t • u) u x := fun x => by
    simpa using ((hasDerivAt_id x).smul_const u).const_add y
  have hL : HasFDerivAt (fderiv ℝ f) L y := (cont_diff_two_implies_fderiv_differentiable hf).hasFDerivAt
  have hg0 : g 0 = 0 := by simp [hg, hm.fderiv_eq_zero]
  have hgd : HasDerivAt g (L u u) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ f (y + t • u)) (L u) 0 := by
      have hL' : HasFDerivAt (fderiv ℝ f) L (y + (0 : ℝ) • u) := by simpa using hL
      exact hL'.comp_hasDerivAt (0 : ℝ) (has_deriv_at_smul_single 0)
    have := h1.clm_apply (hasDerivAt_const (0 : ℝ) u)
    simpa [hg] using this
  have h_eventually_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < 0 := by
    have hs := hgd.tendsto_slope_zero_right
    have : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (g (0 + t) - g 0) < 0 :=
      hs.eventually (gt_mem_nhds hneg)
    filter_upwards [this, self_mem_nhdsWithin] with t ht h_t_pos
    simp only [zero_add, hg0, sub_zero, smul_eq_mul] at ht
    exact (mul_neg_iff.mp ht).elim (fun h => h.2) fun h => absurd h.1 (not_lt.mpr (inv_pos.mpr h_t_pos).le)
  have hcont : Continuous fun t : ℝ => y + t • u := by fun_prop
  have htend : Tendsto (fun t : ℝ => y + t • u) (𝓝 0) (𝓝 y) := by simpa using hcont.tendsto 0
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (y + t • u) :=
    htend.eventually (cont_diff_two_implies_eventually_differentiable hf)
  have exists_orthogonal_nilpotent_element : ∀ᶠ t in 𝓝 (0 : ℝ), f y ≤ f (y + t • u) := htend.eventually hm
  obtain ⟨a, ha, hA⟩ := Metric.eventually_nhds_iff_ball.mp (hdiff.and exists_orthogonal_nilpotent_element)
  obtain ⟨b, hb, hB⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp h_eventually_neg)
  set t := min (a / 2) (b / 2) with ht
  have h_t_pos : 0 < t := lt_min (half_pos ha) (by have := hb; simp at this; linarith)
  have product_valuation_bound_relation_valuation_construction : t < b := by
    have : (0 : ℝ) < b := by simpa using hb
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hypotheses_imply_all_satisfying : ∀ s ∈ Icc 0 t, s ∈ ball (0 : ℝ) a := fun s hs => by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt hs.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self ha))
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => f (y + s • u)) g h_t_pos
    (fun s hs => ((hA s (hypotheses_imply_all_satisfying s hs)).1.hasFDerivAt.comp_hasDerivAt s (has_deriv_at_smul_single s)).continuousAt.continuousWithinAt)
    (fun s hs => by
      exact (hA s (hypotheses_imply_all_satisfying s (Ioo_subset_Icc_self hs))).1.hasFDerivAt.comp_hasDerivAt s (has_deriv_at_smul_single s))
  have alg_elem_in_bot_over_alg_closed : g c < 0 := hB ⟨hc.1, lt_trans hc.2 product_valuation_bound_relation_valuation_construction⟩
  have hft := (hA t (hypotheses_imply_all_satisfying t ⟨h_t_pos.le, le_rfl⟩)).2
  rw [hcs] at alg_elem_in_bot_over_alg_closed
  simp only [zero_smul, add_zero, sub_zero] at alg_elem_in_bot_over_alg_closed
  have : f (y + t • u) - f y < 0 := by
    have := div_neg_iff.mp alg_elem_in_bot_over_alg_closed
    rcases this with h | h
    · exact absurd h.2 (not_lt.mpr h_t_pos.le)
    · exact h.1
  linarith

theorem local_min_second_form_nonneg {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hm : IsLocalMin f y) (v : E) :
    0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation f y v := by
  unfold complex_hessian_quadratic_form_main_multivariable_approximation
  have := local_min_second_derivative_nonneg hf hm v
  have := local_min_second_derivative_nonneg hf hm (I • v)
  positivity

theorem second_order_local_max_inequality {w ψ : E → ℝ} {y : E} (hw : ContDiffAt ℝ 2 w y) (hψ : ContDiffAt ℝ 2 ψ y)
    (hm : IsLocalMax (w - ψ) y) (v : E) : complex_hessian_quadratic_form_main_multivariable_approximation w y v ≤ complex_hessian_quadratic_form_main_multivariable_approximation ψ y v := by
  have exists_orthogonal_nilpotent_element : IsLocalMin (ψ - w) y := by
    have := hm.neg
    simpa [neg_sub, Pi.neg_def, Pi.sub_def] using this
  have := local_min_second_form_nonneg (hψ.sub hw) exists_orthogonal_nilpotent_element v
  rw [show (fun x => ψ x - w x) = ψ - w from rfl, sub_linearity hψ hw] at this
  linarith

variable {n : ℕ}

private lemma directional_derivative_smul_second_derivative_properties (g : complex_vector_main_multivariable_approximation n → ℂ) (y w : complex_vector_main_multivariable_approximation n) (r : ℝ) :
    complex_holomorphic_derivative g y (r • w) = r * complex_holomorphic_derivative g y w := by
  simp only [complex_holomorphic_derivative]
  rw [show I • (r • w) = r • (I • w) from smul_comm _ _ _, map_smul, map_smul]
  simp only [Complex.real_smul]
  ring

private lemma directional_derivative_I_smul (g : complex_vector_main_multivariable_approximation n → ℂ) (y w : complex_vector_main_multivariable_approximation n) : complex_holomorphic_derivative g y (I • w) = -I * complex_holomorphic_derivative g y w := by
  simp only [complex_holomorphic_derivative, smul_smul, I_mul_I, neg_smul, one_smul, map_neg]
  ring_nf
  rw [I_sq]
  ring

private lemma sesqform_add_right (g : complex_vector_main_multivariable_approximation n → ℂ) (y w z : complex_vector_main_multivariable_approximation n) : complex_holomorphic_derivative g y (w + z) = complex_holomorphic_derivative g y w + complex_holomorphic_derivative g y z := by
  simp only [complex_holomorphic_derivative, smul_add, map_add]
  ring

private lemma bilinear_smul_conj (g : complex_vector_main_multivariable_approximation n → ℂ) (y w : complex_vector_main_multivariable_approximation n) (c : ℂ) :
    complex_holomorphic_derivative g y (c • w) = (starRingEnd ℂ) c * complex_holomorphic_derivative g y w := by
  have hc : c • w = (c.re : ℝ) • w + (c.im : ℝ) • (I • w) := by
    conv_lhs => rw [← re_add_im c]
    rw [add_smul, mul_comm, mul_smul, Complex.coe_smul, Complex.coe_smul]
    congr 1
    exact smul_comm _ _ _
  rw [hc, sesqform_add_right, directional_derivative_smul_second_derivative_properties, directional_derivative_smul_second_derivative_properties, directional_derivative_I_smul]
  apply Complex.ext <;> simp

private lemma sesqform_expand_finsupp (g : complex_vector_main_multivariable_approximation n → ℂ) (y v : complex_vector_main_multivariable_approximation n) :
    complex_holomorphic_derivative g y v = ∑ j, (starRingEnd ℂ) (v j) * complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j) := by
  have boolean_component_weight : v = ∑ j, v j • standard_basis_vector_main_multivariable_approximation j := by
    ext i
    simp [standard_basis_vector_main_multivariable_approximation, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [boolean_component_weight]
  have : ∀ s : Finset (Fin n), complex_holomorphic_derivative g y (∑ j ∈ s, v j • standard_basis_vector_main_multivariable_approximation j) = ∑ j ∈ s, (starRingEnd ℂ) (v j) * complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have := directional_derivative_smul_second_derivative_properties g y 0 0
      simpa using this
    | insert a s map_4 ih => rw [Finset.sum_insert map_4, Finset.sum_insert map_4, sesqform_add_right, bilinear_smul_conj, ih]
  exact this _

theorem directional_derivative_cauchy_schwarz {g : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (_hg : DifferentiableAt ℝ g y) (v : complex_vector_main_multivariable_approximation n) :
    ‖complex_holomorphic_derivative g y v‖ ^ 2 ≤ (∑ j, ‖complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j)‖ ^ 2) * squared_norm_sum_main_multivariable_approximation v := by
  rw [sesqform_expand_finsupp]
  have h1 : ‖∑ j, (starRingEnd ℂ) (v j) * complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j)‖ ≤ ∑ j, ‖v j‖ * ‖complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j)‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) fun j => ‖complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j)‖
  calc ‖∑ j, (starRingEnd ℂ) (v j) * complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j)‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2
    _ = _ := by rw [squared_norm_sum_main_multivariable_approximation, mul_comm]

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.smooth_approximation_tools.second_derivative_properties
