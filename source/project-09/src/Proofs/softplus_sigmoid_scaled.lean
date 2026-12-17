import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation

private def softplus_scaled (w s : ℝ) : ℝ := w * Real.log (1 + Real.exp (s / w))

private def sigmoid_scaled (w s : ℝ) : ℝ := Real.exp (s / w) / (1 + Real.exp (s / w))

private lemma softplus_scaled_smooth (w : ℝ) : ContDiff ℝ ∞ (softplus_scaled w) :=
  contDiff_const.mul ((contDiff_const.add (contDiff_id.div_const w).exp).log fun s => by positivity)

private lemma exp_div_deriv (w s : ℝ) :
    HasDerivAt (fun s => Real.exp (s / w)) (Real.exp (s / w) * (1 / w)) s :=
  ((hasDerivAt_id s).div_const w).exp

private lemma softplus_scaled_deriv_eq_sigmoid {w : ℝ} (hw : w ≠ 0) : deriv (softplus_scaled w) = sigmoid_scaled w := by
  funext s
  have h := (((exp_div_deriv w s).const_add 1).log (by positivity)).const_mul w
  rw [show softplus_scaled w = fun s => w * Real.log (1 + Real.exp (s / w)) from rfl, h.deriv, sigmoid_scaled]
  field_simp

private lemma sigmoid_scaled_deriv {w : ℝ} (hw : w ≠ 0) (s : ℝ) :
    deriv (sigmoid_scaled w) s = sigmoid_scaled w s * (1 - sigmoid_scaled w s) / w := by
  have h := (exp_div_deriv w s).div ((exp_div_deriv w s).const_add 1) (by positivity)
  have h' : HasDerivAt (fun s => Real.exp (s / w) / (1 + Real.exp (s / w)))
      ((Real.exp (s / w) * (1 / w) * (1 + Real.exp (s / w)) - Real.exp (s / w) * (Real.exp (s / w) * (1 / w))) /
        (1 + Real.exp (s / w)) ^ 2) s := h
  rw [show sigmoid_scaled w = fun s => Real.exp (s / w) / (1 + Real.exp (s / w)) from rfl,
    h'.deriv]
  have : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  field_simp

private lemma sigmoid_scaled_pos (w s : ℝ) : 0 < sigmoid_scaled w s := by
  unfold sigmoid_scaled; positivity

private lemma sigmoid_scaled_lt_one (w s : ℝ) : sigmoid_scaled w s < 1 := by
  unfold sigmoid_scaled
  rw [div_lt_one (by positivity)]
  linarith

private lemma softplus_scaled_nonneg {w : ℝ} (hw : 0 ≤ w) (s : ℝ) : 0 ≤ softplus_scaled w s :=
  mul_nonneg hw (Real.log_nonneg (by linarith [Real.exp_pos (s / w)]))

private lemma softplus_scaled_le_s {w : ℝ} (hw : 0 < w) (s : ℝ) : s - softplus_scaled w s ≤ 0 := by
  unfold softplus_scaled
  have h : s / w ≤ Real.log (1 + Real.exp (s / w)) := by
    have := Real.log_le_log (Real.exp_pos (s / w)) (by linarith : Real.exp (s / w) ≤ 1 + Real.exp (s / w))
    rwa [Real.log_exp] at this
  have := mul_le_mul_of_nonneg_left h hw.le
  rw [mul_div_cancel₀ s hw.ne'] at this
  linarith

private lemma softplus_bound_by_log_two_when_sigmoid_le_half {w s : ℝ} (hw : 0 < w) (h : sigmoid_scaled w s ≤ 1 / 2) :
    softplus_scaled w s ≤ w * Real.log 2 := by
  unfold sigmoid_scaled at h
  unfold softplus_scaled
  have hp : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  rw [div_le_iff₀ hp] at h
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hp (by linarith)) hw.le

private lemma exp_ratio_lower_bound {w s : ℝ} (h : 1 / 2 ≤ sigmoid_scaled w s) : 1 ≤ Real.exp (s / w) := by
  unfold sigmoid_scaled at h
  have hp : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  rw [le_div_iff₀ hp] at h
  linarith

private lemma nonneg_s_from_ratio {w s : ℝ} (hw : 0 < w) (h : 1 / 2 ≤ sigmoid_scaled w s) : 0 ≤ s := by
  have h1 := exp_ratio_lower_bound h
  have h2 : 0 ≤ s / w := by
    have := Real.log_nonneg h1
    rwa [Real.log_exp] at this
  have := mul_nonneg hw.le h2
  rwa [mul_div_cancel₀ s hw.ne'] at this

private lemma aux_fn_lower_bound_log2 {w s : ℝ} (hw : 0 < w) (h : 1 / 2 ≤ sigmoid_scaled w s) :
    -(w * Real.log 2) ≤ s - softplus_scaled w s := by
  have h1 := exp_ratio_lower_bound h
  unfold softplus_scaled
  have h2 : Real.log (1 + Real.exp (s / w)) ≤ Real.log 2 + s / w := by
    have h3 : Real.log (2 * Real.exp (s / w)) = Real.log 2 + s / w := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    rw [← h3]
    exact Real.log_le_log (by positivity) (by linarith)
  have := mul_le_mul_of_nonneg_left h2 hw.le
  rw [mul_add, mul_div_cancel₀ s hw.ne'] at this
  linarith

private lemma abs_s_log_bound {w s ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (h₁ : ε < sigmoid_scaled w s)
    (h₂ : sigmoid_scaled w s < 1 - ε) : |s| < w * Real.log (1 / ε) := by
  unfold sigmoid_scaled at h₁ h₂
  set e := Real.exp (s / w) with he
  have he0 : 0 < e := Real.exp_pos _
  have hp : (0 : ℝ) < 1 + e := by positivity
  rw [lt_div_iff₀ hp] at h₁
  rw [div_lt_iff₀ hp] at h₂
  have epsilon_minus_one_mem : ε < 1 / 2 := by nlinarith
  have bound_monotone_exponent : e < 1 / ε := by rw [lt_div_iff₀ hε]; nlinarith
  have hlo : ε < e := by nlinarith
  have hs : s = w * Real.log e := by rw [he, Real.log_exp, mul_div_cancel₀ s hw.ne']
  have complexification_tensor_lift : Real.log e < Real.log (1 / ε) := Real.log_lt_log he0 bound_monotone_exponent
  have hL2 : -Real.log (1 / ε) < Real.log e := by
    rw [one_div, Real.log_inv, neg_neg]; exact Real.log_lt_log hε hlo
  rw [hs, abs_lt]
  constructor <;> nlinarith

private lemma fderiv2_sub_cone_bound_implication_chain {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) :
    fderiv ℝ (fderiv ℝ (f - h)) y = fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ h) y := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : fderiv ℝ (f - h) =ᶠ[𝓝 y] fderiv ℝ f - fderiv ℝ h := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with z hfz h_diff
    exact fderiv_sub (hfz.differentiableAt (by norm_num)) (h_diff.differentiableAt (by norm_num))
  rw [homogeneous_form_eval_diophantine_approximation_main_2.fderiv_eq]
  exact fderiv_sub ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma fderiv2_add_cone_bound_implication_chain {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) :
    fderiv ℝ (fderiv ℝ (f + h)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ h) y := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : fderiv ℝ (f + h) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ h := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with z hfz h_diff
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (h_diff.differentiableAt (by norm_num))
  rw [homogeneous_form_eval_diophantine_approximation_main_2.fderiv_eq]
  exact fderiv_add ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma sub_linearity {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    complex_hessian_quadratic_form_main_multivariable_approximation (f - h) y v = complex_hessian_quadratic_form_main_multivariable_approximation f y v - complex_hessian_quadratic_form_main_multivariable_approximation h y v := by
  simp only [complex_hessian_quadratic_form_main_multivariable_approximation, fderiv2_sub_cone_bound_implication_chain hf hh]
  simp only [FunLike.coe_sub, Pi.sub_apply]
  ring

private lemma hessian_additive {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    complex_hessian_quadratic_form_main_multivariable_approximation (f + h) y v = complex_hessian_quadratic_form_main_multivariable_approximation f y v + complex_hessian_quadratic_form_main_multivariable_approximation h y v := by
  simp only [complex_hessian_quadratic_form_main_multivariable_approximation, fderiv2_add_cone_bound_implication_chain hf hh]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

private lemma squared_norm_complex_map_continuous_away_from_origin {N : ℕ} {t : complex_vector_main_multivariable_approximation N → ℝ} (ht : ContDiffOn ℝ ∞ t {0}ᶜ)
    {v : complex_vector_main_multivariable_approximation N → complex_vector_main_multivariable_approximation N} (boolean_component_weight : Continuous v) :
    ContinuousOn (fun y => ‖complex_anti_holomorphic_derivative (fun z => (t z : ℂ)) y (v y)‖ ^ 2) {0}ᶜ := by
  have hT : ContDiffOn ℝ ∞ (fun z => (t z : ℂ)) {0}ᶜ := ofRealCLM.contDiff.comp_contDiffOn ht
  have hD := hT.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  have h1 := hD.clm_apply boolean_component_weight.continuousOn
  have h2 := hD.clm_apply (boolean_component_weight.const_smul I).continuousOn
  simp only [complex_anti_holomorphic_derivative]
  exact ((h1.sub (continuousOn_const.mul h2)).div_const 2).norm.pow 2

private lemma norm_continuity {N : ℕ} : Continuous (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma fderiv_nonzero_implies_wirtinger_nonzero_on_span {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {t : E → ℝ} {y : E}
    (ht : DifferentiableAt ℝ t y) {s : Set E} {V : E} (hV : V ∈ Submodule.span ℂ s)
    (kernel_nonzero : fderiv ℝ t y V ≠ 0) : ∃ v ∈ s, complex_anti_holomorphic_derivative (fun z => (t z : ℂ)) y v ≠ 0 := by
  set D := fderiv ℝ t y with hD
  have hd : fderiv ℝ (fun z => (t z : ℂ)) y = ofRealCLM.comp D :=
    (ofRealCLM.hasFDerivAt.comp y ht.hasFDerivAt).fderiv
  have h_deriv_formula : ∀ v, complex_anti_holomorphic_derivative (fun z => (t z : ℂ)) y v = ((D v : ℂ) - I * (D (I • v) : ℂ)) / 2 := by
    intro v; simp only [complex_anti_holomorphic_derivative, hd, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (c : ℂ) (v : E), c • v = c.re • v + c.im • (I • v) := by
    intro c v
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  let W : Submodule ℂ E :=
    { carrier := {v | D v = 0 ∧ D (I • v) = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [mem_ofPred_eq, map_add, smul_add, ha.1, hb.1, ha.2, hb.2, add_zero, and_self]
      zero_mem' := by simp
      smul_mem' := fun c v boolean_component_weight => by
        have complex_structure_sq : I • I • v = -v := by rw [smul_smul, I_mul_I, neg_one_smul]
        refine ⟨?_, ?_⟩
        · show D (c • v) = 0
          rw [aeval_scaling_homogeneous_norm_and_integral_dependence, map_add, map_smul D c.re v, map_smul D c.im (I • v), boolean_component_weight.1, boolean_component_weight.2]; simp
        · show D (I • c • v) = 0
          rw [show I • c • v = c • I • v from smul_comm I c v, aeval_scaling_homogeneous_norm_and_integral_dependence c (I • v), map_add, map_smul D c.re (I • v),
            map_smul D c.im (I • I • v), complex_structure_sq, map_neg, boolean_component_weight.1, boolean_component_weight.2]; simp }
  by_contra h
  push Not at h
  have h_log_sum_bound : s ⊆ W := fun v boolean_component_weight => by
    have h0 := h v boolean_component_weight
    rw [h_deriv_formula] at h0
    have h1 : (D v : ℂ) - I * (D (I • v) : ℂ) = 0 := by
      rcases div_eq_zero_iff.mp h0 with h | h
      · exact h
      · norm_num at h
    have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h1
    have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h1
    simp at hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt
    exact ⟨hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt⟩
  exact kernel_nonzero (Submodule.span_le.mpr h_log_sum_bound hV).1

private lemma compact_positive_lower_bound_cone_bound_implication_chain {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {t P : X → ℝ} (ht : ContinuousOn t S) (hP : ContinuousOn P S) (hP0 : ∀ y ∈ S, 0 ≤ P y)
    (hpos : ∀ y ∈ S, t y = 0 → 0 < P y) : ∃ τ > 0, ∃ m > 0, ∀ y ∈ S, |t y| < τ → m ≤ P y := by
  rcases S.eq_empty_or_nonempty with rfl | kernel_nonzero
  · exact ⟨1, one_pos, 1, one_pos, fun y hy => absurd hy (notMem_empty y)⟩
  obtain ⟨x, hx, exists_orthogonal_nilpotent_element⟩ := hS.exists_isMinOn kernel_nonzero (ht.abs.add hP)
  have hx0 : 0 < |t x| + P x := by
    rcases eq_or_ne (t x) 0 with h | h
    · rw [h, abs_zero, zero_add]; exact hpos x hx h
    · have := abs_pos.mpr h; linarith [hP0 x hx]
  refine ⟨(|t x| + P x) / 2, by positivity, (|t x| + P x) / 2, by positivity, fun y hy h_bound_54 => ?_⟩
  have := isMinOn_iff.mp exists_orthogonal_nilpotent_element y hy
  simp only [Pi.add_apply] at this
  linarith [abs_nonneg (t y)]

private lemma cone_scalar_decomposition_cone_bound_implication_chain {N n : ℕ} (C : Cone N n)
    (hC : ∀ y ∈ C.cone_set, ∀ c : ℂ, c ≠ 0 → c • y ∈ C.cone_set) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ y' ∈ {z ∈ C.cone_set | squared_norm_sum_main_multivariable_approximation z = 1}, y = c • y' := by
  have hy0 : y ≠ 0 := hy.1
  have hpos : 0 < squared_norm_sum_main_multivariable_approximation y := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩
  set r := Real.sqrt (squared_norm_sum_main_multivariable_approximation y) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  refine ⟨r, hc, (r : ℂ)⁻¹ • y, ⟨hC y hy _ (inv_ne_zero hc), ?_⟩, (smul_inv_smul₀ hc y).symm⟩
  have hn : ∀ i, ‖((r : ℂ)⁻¹ • y) i‖ ^ 2 = r⁻¹ ^ 2 * ‖y i‖ ^ 2 := by
    intro i
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_of_nonneg hr0.le, mul_pow]
  simp only [squared_norm_sum_main_multivariable_approximation, hn, ← Finset.mul_sum]
  change r⁻¹ ^ 2 * squared_norm_sum_main_multivariable_approximation y = 1
  rw [inv_pow, hr, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma smooth_sum_main_multivariable_approximation {N : ℕ} {f h : complex_vector_main_multivariable_approximation N → ℝ} (hf : smooth_scale_invariant f) (hh : smooth_scale_invariant h) :
    smooth_scale_invariant (f + h) :=
  ⟨hf.1.add hh.1, fun c y hc => by simp only [Pi.add_apply, hf.2 c y hc, hh.2 c y hc]⟩

private lemma sub_preserves_property {N : ℕ} {f h : complex_vector_main_multivariable_approximation N → ℝ} (hf : smooth_scale_invariant f) (hh : smooth_scale_invariant h) :
    smooth_scale_invariant (f - h) :=
  ⟨hf.1.sub hh.1, fun c y hc => by simp only [Pi.sub_apply, hf.2 c y hc, hh.2 c y hc]⟩

theorem main_proposition_chain_consequence : prop_chain_a_implication := by
  intro h_intro_36 h_weight_bound_3 h_regularization height_with_unity_prepended h_height_prepended h_intro_var_2 N n C δ φ ψ η hn hη hφ hψ hypothesis_x
  obtain ⟨h_phi_exists, quasiconvex_descendant⟩ := hφ
  have h_cone_bound_2 := h_regularization N n C.toCone
  have h_measure_bound : ∀ y ∈ C.cone_set, y ≠ 0 := fun y hy => hy.1
  have hopen : IsOpen ({0}ᶜ : Set (complex_vector_main_multivariable_approximation N)) := isOpen_compl_singleton
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have smooth_scale_cont_diff : ∀ {f : complex_vector_main_multivariable_approximation N → ℝ}, smooth_scale_invariant f → ∀ {y : complex_vector_main_multivariable_approximation N}, y ≠ 0 → ContDiffAt ℝ 2 f y :=
    fun hf y hy => (hf.1.contDiffAt (hopen.mem_nhds hy)).of_le h2
  set S : Set (complex_vector_main_multivariable_approximation N) := {y ∈ C.cone_set | squared_norm_sum_main_multivariable_approximation y = 1} with h_s_def_3
  have is_compact_x : IsCompact S := h_cone_bound_2.1
  have s_subset_weighted : S ⊆ C.cone_set := fun y hy => hy.1
  have hS0 : S ⊆ {0}ᶜ := fun y hy => h_measure_bound y hy.1
  obtain ⟨ε₁, hε₁, h_lin_indep_smul⟩ := (h_height_prepended N n C δ hn).2.2.2 φ h_phi_exists S s_subset_weighted is_compact_x (fun y hy => quasiconvex_descendant y hy.1)
  have h_self_nhds_set := h_lin_indep_smul.self_of_nhdsSet
  have hdc : ContinuousOn (fun y => ψ y - φ y) S :=
    (hψ.1.continuousOn.mono hS0).sub (h_phi_exists.1.continuousOn.mono hS0)
  set K : Set (complex_vector_main_multivariable_approximation N) := S ∩ (fun y => ψ y - φ y) ⁻¹' Iic (η / 2) with h_k_def_2
  have h_is_compact : IsCompact K :=
    is_compact_x.of_isClosed_subset (hdc.preimage_isClosed_of_isClosed is_compact_x.isClosed isClosed_Iic) inter_subset_left
  have k_subset_finsupp : K ⊆ C.cone_set := fun y hy => hy.1.1
  obtain ⟨ε₂, hε₂, h_epsilon_bound_3⟩ := (h_height_prepended N n C δ hn).2.2.2 ψ hψ K k_subset_finsupp h_is_compact (fun y hy => hypothesis_x y hy.1.1 (by
    have := hy.2
    simp only [mem_preimage, mem_Iic] at this
    linarith))
  have self_of_nhds_set := h_epsilon_bound_3.self_of_nhdsSet
  set η₁ := min (ε₂ / 2) (η / 4) with eta1_def
  have hη₁ : 0 < η₁ := lt_min (by positivity) (by positivity)
  have h_eta_le_half : η₁ ≤ ε₂ / 2 := min_le_left _ _
  have eta_le_quarter : η₁ ≤ η / 4 := min_le_right _ _
  obtain ⟨g, h_destruct_2, h_g_property_3, g_exists⟩ := h_intro_var_2 N n C.toCone (ψ - φ) (sub_preserves_property hψ h_phi_exists) η₁ hη₁
  set ψ₁ := ψ + g with eq_psi_def
  have h_smooth_scale_invariant_3 : smooth_scale_invariant ψ₁ := smooth_sum_main_multivariable_approximation hψ h_destruct_2
  set t := φ - ψ₁ with t_def
  have h_smooth_scale_invariant : smooth_scale_invariant t := sub_preserves_property h_phi_exists h_smooth_scale_invariant_3
  have htv : ∀ z, t z = φ z - ψ z - g z := fun z => by
    simp only [t_def, eq_psi_def, Pi.sub_apply, Pi.add_apply]; ring
  obtain ⟨b₁, hb₁⟩ := (height_with_unity_prepended N n C δ φ h_phi_exists).2.1
  obtain ⟨b₂, hb₂⟩ := (height_with_unity_prepended N n C δ ψ₁ h_smooth_scale_invariant_3).2.1
  set B := |b₁| + |b₂| with b_def
  have hB : 0 ≤ B := by positivity
  have schur_complement_nonneg : ∀ y ∈ C.cone_set, ∀ V, 0 ≤ normalized_schur_complement y V := fun y hy V => (((h_weight_bound_3 N 0).2 y (h_measure_bound y hy)).2 V).2.1
  have hlt : ∀ y ∈ C.cone_set, ∀ V, |complex_hessian_quadratic_form_main_multivariable_approximation φ y V - complex_hessian_quadratic_form_main_multivariable_approximation ψ₁ y V| ≤ B * normalized_schur_complement y V := by
    intro y hy V
    have h1 := (hb₁ y hy).2 V
    have h2 := (hb₂ y hy).2 V
    have hf := schur_complement_nonneg y hy V
    calc |complex_hessian_quadratic_form_main_multivariable_approximation φ y V - complex_hessian_quadratic_form_main_multivariable_approximation ψ₁ y V| ≤ |complex_hessian_quadratic_form_main_multivariable_approximation φ y V| + |complex_hessian_quadratic_form_main_multivariable_approximation ψ₁ y V| := abs_sub _ _
      _ ≤ b₁ * normalized_schur_complement y V + b₂ * normalized_schur_complement y V := add_le_add h1.2.1 h2.2.1
      _ ≤ |b₁| * normalized_schur_complement y V + |b₂| * normalized_schur_complement y V :=
          add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hf)
            (mul_le_mul_of_nonneg_right (le_abs_self _) hf)
      _ = B * normalized_schur_complement y V := by rw [b_def]; ring
  obtain ⟨R, e, σ, -, hσ⟩ := h_cone_bound_2.2.1
  set exponential_weight_set : Fin R → complex_vector_main_multivariable_approximation N → complex_vector_main_multivariable_approximation N := fun i y l => MvPolynomial.eval y (σ i l) with h_intro_var_17
  have busemann_retraction : ∀ y ∈ C.cone_set, ∀ i, C.busemann_retraction_structure y (exponential_weight_set i y) :=
    fun y hy i => (hσ y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have exp_weight_continuous : ∀ i, Continuous (exponential_weight_set i) := fun i => continuous_pi fun l => MvPolynomial.continuous_eval _
  set P : complex_vector_main_multivariable_approximation N → ℝ := fun y => ∑ i, ‖complex_anti_holomorphic_derivative (fun z => (t z : ℂ)) y (exponential_weight_set i y)‖ ^ 2 with h_p_def_2
  have hPc : ContinuousOn P S :=
    (continuousOn_finsetSum _ fun i _ => squared_norm_complex_map_continuous_away_from_origin h_smooth_scale_invariant.1 (exp_weight_continuous i)).mono hS0
  have hP0 : ∀ y, 0 ≤ P y := fun y => Finset.sum_nonneg fun i _ => by positivity
  have hq_inv : ∀ y ∈ S, t y = 0 → 0 < P y := by
    intro y hy h_bound_54
    have hy0 := h_measure_bound y hy.1
    obtain ⟨V, mem_v, hV⟩ := g_exists y hy.1 (by
      simp only [Pi.sub_apply]
      linarith [htv y])
    have hfg : (ψ - φ) + g = fun z => -t z := by
      funext z; simp only [Pi.add_apply, Pi.sub_apply, htv z]; ring
    rw [hfg, show (fun z => -t z) = -t from rfl, fderiv_neg] at hV
    have hV' : fderiv ℝ t y V ≠ 0 := by
      intro h0; apply hV; simp [h0]
    have hdiff : DifferentiableAt ℝ t y := (smooth_scale_cont_diff h_smooth_scale_invariant hy0).differentiableAt (by norm_num)
    obtain ⟨v, ⟨i, rfl⟩, boolean_component_weight⟩ := fderiv_nonzero_implies_wirtinger_nonzero_on_span hdiff ((hσ y hy.1 V).1 mem_v) hV'
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr boolean_component_weight) 2⟩
  obtain ⟨τ₀, h_tau0_nonneg, m, hm, p_eq_maximal_ideal⟩ := compact_positive_lower_bound_cone_bound_implication_chain is_compact_x (h_smooth_scale_invariant.1.continuousOn.mono hS0) hPc
    (fun y _ => hP0 y) hq_inv
  obtain ⟨F, hF⟩ : ∃ F, ∀ y ∈ S, ∑ i, normalized_schur_complement y (exponential_weight_set i y) ≤ F := by
    obtain ⟨F, hF⟩ := is_compact_x.exists_bound_of_continuousOn (f := fun y => ∑ i, squared_norm_sum_main_multivariable_approximation (exponential_weight_set i y))
      (continuous_finsetSum _ fun i _ => norm_continuity.comp (exp_weight_continuous i)).continuousOn
    refine ⟨F, fun y hy => ?_⟩
    calc ∑ i, normalized_schur_complement y (exponential_weight_set i y) ≤ ∑ i, squared_norm_sum_main_multivariable_approximation (exponential_weight_set i y) := Finset.sum_le_sum fun i _ => by
          have := (((h_weight_bound_3 N 0).2 y (h_measure_bound y hy.1)).2 (exponential_weight_set i y)).2.2.1
          rwa [hy.2, div_one] at this
      _ ≤ F := le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hF y hy)
  set ε₃ := min ε₁ ε₂ with epsilon3_def_proof
  have h_eps_div_three_pos : 0 < ε₃ := lt_min hε₁ hε₂
  have h_eps3_le_eps1 : ε₃ ≤ ε₁ := min_le_left _ _
  have h_min_le_right : ε₃ ≤ ε₂ := min_le_right _ _
  set ε := min (1 / 4) (ε₃ / (2 * (B + 1))) with set_eps
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have eps_le_quarter : ε ≤ 1 / 4 := min_le_left _ _
  have h_eps_b_bound : ε * B ≤ ε₃ / 2 := by
    have h : ε ≤ ε₃ / (2 * (B + 1)) := min_le_right _ _
    have h' : ε₃ / (2 * (B + 1)) * B ≤ ε₃ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right h hB) h'
  set L := Real.log (1 / ε) with hessian_def
  have hL : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set F' := max F 0 with def_f_prime
  have hF' : 0 ≤ F' := le_max_right _ _
  set w := min (min (ε₃ / 4) (τ₀ / (2 * (L + 1)))) (ε * m / (4 * (B * F' + 1))) with h_w_def
  have hw : 0 < w := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have eps_le_scaled : w ≤ ε₃ / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have h_w_lt_tau : w * L < τ₀ := by
    have h : w ≤ τ₀ / (2 * (L + 1)) := le_trans (min_le_left _ _) (min_le_right _ _)
    have h' : w * (2 * (L + 1)) ≤ τ₀ := by rwa [le_div_iff₀ (by positivity)] at h
    linarith [mul_nonneg hw.le hL]
  have h_wm_formula : B * F' < ε / (2 * w) * m := by
    have h : w ≤ ε * m / (4 * (B * F' + 1)) := min_le_right _ _
    have h' : w * (4 * (B * F' + 1)) ≤ ε * m := by rwa [le_div_iff₀ (by positivity)] at h
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    linarith [mul_nonneg (mul_nonneg hB hF') hw.le]
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_w_log_bound : w * Real.log 2 ≤ w := by simpa using mul_le_mul_of_nonneg_left h_log_two_nonneg hw.le
  have hκ : ContDiff ℝ ∞ (softplus_scaled w) := softplus_scaled_smooth w
  set χ : complex_vector_main_multivariable_approximation N → ℝ := φ - softplus_scaled w ∘ t with w_def_x
  have chi_eq_phi_minus_softplus : ∀ z, χ z = φ z - softplus_scaled w (t z) := fun z => rfl
  have h_scale_invariant : smooth_scale_invariant χ := ⟨h_phi_exists.1.sub (hκ.comp_contDiffOn h_smooth_scale_invariant.1), fun c y hc => by
    rw [chi_eq_phi_minus_softplus, chi_eq_phi_minus_softplus, h_phi_exists.2 c y hc, h_smooth_scale_invariant.2 c y hc]⟩
  have h_main_hypothesis : ∀ y, y ≠ 0 → ∀ V, complex_hessian_quadratic_form_main_multivariable_approximation χ y V = complex_hessian_quadratic_form_main_multivariable_approximation φ y V - sigmoid_scaled w (t y) * (complex_hessian_quadratic_form_main_multivariable_approximation φ y V - complex_hessian_quadratic_form_main_multivariable_approximation ψ₁ y V) -
      sigmoid_scaled w (t y) * (1 - sigmoid_scaled w (t y)) / w * ‖complex_anti_holomorphic_derivative (fun z => (t z : ℂ)) y V‖ ^ 2 := by
    intro y hy V
    have h_softplus_cont_diff : ContDiffAt ℝ 2 (softplus_scaled w) (t y) := hκ.contDiffAt.of_le h2
    have h1 : complex_hessian_quadratic_form_main_multivariable_approximation χ y V = complex_hessian_quadratic_form_main_multivariable_approximation φ y V - complex_hessian_quadratic_form_main_multivariable_approximation (softplus_scaled w ∘ t) y V :=
      sub_linearity (smooth_scale_cont_diff h_phi_exists hy) (h_softplus_cont_diff.comp y (smooth_scale_cont_diff h_smooth_scale_invariant hy)) V
    have h2' := h_intro_36.2.2.1 (complex_vector_main_multivariable_approximation N) (softplus_scaled w) t y V (smooth_scale_cont_diff h_smooth_scale_invariant hy) h_softplus_cont_diff
    have h3 : complex_hessian_quadratic_form_main_multivariable_approximation t y V = complex_hessian_quadratic_form_main_multivariable_approximation φ y V - complex_hessian_quadratic_form_main_multivariable_approximation ψ₁ y V := sub_linearity (smooth_scale_cont_diff h_phi_exists hy) (smooth_scale_cont_diff h_smooth_scale_invariant_3 hy) V
    rw [softplus_scaled_deriv_eq_sigmoid hw.ne', sigmoid_scaled_deriv hw.ne', h3] at h2'
    rw [h1, h2']
    ring
  have group_convolution_form : ∀ y, y ≠ 0 → ∀ V, C.submodule_x δ χ y V = (1 - sigmoid_scaled w (t y)) * C.submodule_x δ φ y V +
      sigmoid_scaled w (t y) * C.submodule_x δ ψ₁ y V -
      sigmoid_scaled w (t y) * (1 - sigmoid_scaled w (t y)) / w * ‖complex_anti_holomorphic_derivative (fun z => (t z : ℂ)) y V‖ ^ 2 := by
    intro y hy V
    simp only [cone_with_dual_gauss_kernel.submodule_x]
    rw [h_main_hypothesis y hy V]
    ring
  have root_height_bound : ∀ y ∈ S, C.good_frame_exists δ χ y := by
    intro y hy
    have hy0 := h_measure_bound y hy.1
    have h_lam_nonneg := sigmoid_scaled_pos w (t y)
    have sigmoid_lt_one_x := sigmoid_scaled_lt_one w (t y)
    set lam := sigmoid_scaled w (t y) with is_homogeneous
    have hk : 0 ≤ lam * (1 - lam) / w := div_nonneg (mul_nonneg h_lam_nonneg.le (by linarith)) hw.le
    rcases le_or_gt lam ε with hA | hA
    · refine h_self_nhds_set y hy hy.1 χ ?_ ?_
      · have := softplus_bound_by_log_two_when_sigmoid_le_half hw (s := t y) (by linarith)
        rw [chi_eq_phi_minus_softplus]
        linarith
      · intro V _
        rw [h_main_hypothesis y hy0 V]
        have hf := schur_complement_nonneg y hy.1 V
        have hd := (abs_le.mp (hlt y hy.1 V)).1
        have hq : 0 ≤ lam * (1 - lam) / w * ‖complex_anti_holomorphic_derivative (fun z => (t z : ℂ)) y V‖ ^ 2 := by positivity
        have h1 : lam * (B * normalized_schur_complement y V) ≤ ε₁ * normalized_schur_complement y V := by
          calc lam * (B * normalized_schur_complement y V) ≤ ε * (B * normalized_schur_complement y V) := mul_le_mul_of_nonneg_right hA (by positivity)
            _ = (ε * B) * normalized_schur_complement y V := by ring
            _ ≤ (ε₃ / 2) * normalized_schur_complement y V := mul_le_mul_of_nonneg_right h_eps_b_bound hf
            _ ≤ ε₁ * normalized_schur_complement y V := mul_le_mul_of_nonneg_right (by linarith) hf
        linarith [mul_le_mul_of_nonneg_left hd h_lam_nonneg.le]
    rcases le_or_gt (1 - ε) lam with hB' | hB'
    · have height_of_finite_family_nonneg : 0 ≤ t y := nonneg_s_from_ratio hw (by linarith)
      have hg := abs_le.mp (h_g_property_3 y hy0).1
      have y_hyp : y ∈ K := ⟨hy, by
        simp only [mem_preimage, mem_Iic]
        linarith [htv y]⟩
      refine self_of_nhds_set y y_hyp hy.1 χ ?_ ?_
      · have := aux_fn_lower_bound_log2 hw (s := t y) (by linarith)
        rw [chi_eq_phi_minus_softplus]
        linarith [htv y]
      · intro V _
        rw [h_main_hypothesis y hy0 V]
        have hf := schur_complement_nonneg y hy.1 V
        have hd := (abs_le.mp (hlt y hy.1 V)).2
        have hq : 0 ≤ lam * (1 - lam) / w * ‖complex_anti_holomorphic_derivative (fun z => (t z : ℂ)) y V‖ ^ 2 := by positivity
        have h_approx_split : complex_hessian_quadratic_form_main_multivariable_approximation ψ₁ y V = complex_hessian_quadratic_form_main_multivariable_approximation ψ y V + complex_hessian_quadratic_form_main_multivariable_approximation g y V := hessian_additive (smooth_scale_cont_diff hψ hy0) (smooth_scale_cont_diff h_destruct_2 hy0) V
        have hgl := (abs_le.mp ((h_g_property_3 y hy0).2 V)).2
        have h1 : (1 - lam) * (B * normalized_schur_complement y V) ≤ (ε₂ / 2) * normalized_schur_complement y V := by
          calc (1 - lam) * (B * normalized_schur_complement y V) ≤ ε * (B * normalized_schur_complement y V) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = (ε * B) * normalized_schur_complement y V := by ring
            _ ≤ (ε₃ / 2) * normalized_schur_complement y V := mul_le_mul_of_nonneg_right h_eps_b_bound hf
            _ ≤ (ε₂ / 2) * normalized_schur_complement y V := mul_le_mul_of_nonneg_right (by linarith) hf
        have h3 : η₁ * normalized_schur_complement y V ≤ (ε₂ / 2) * normalized_schur_complement y V := mul_le_mul_of_nonneg_right h_eta_le_half hf
        linarith [mul_le_mul_of_nonneg_left hd (by linarith : (0 : ℝ) ≤ 1 - lam)]
    have habs : |t y| < w * L := abs_s_log_bound hw hε hA hB'
    have h_deriv_approx : m ≤ P y := p_eq_maximal_ideal y hy (by linarith)
    have eps_over_two_w_le : ε / (2 * w) ≤ lam * (1 - lam) / w := by
      rw [div_le_div_iff₀ (by positivity) hw]
      have : ε / 2 ≤ lam * (1 - lam) := by nlinarith
      linarith [mul_le_mul_of_nonneg_right this hw.le]
    have reindex_valuation : ∀ i, C.submodule_x δ χ y (exponential_weight_set i y) ≤
        B * normalized_schur_complement y (exponential_weight_set i y) - lam * (1 - lam) / w * ‖complex_anti_holomorphic_derivative (fun z => (t z : ℂ)) y (exponential_weight_set i y)‖ ^ 2 := by
      intro i
      rw [group_convolution_form y hy0]
      have hf := schur_complement_nonneg y hy.1 (exponential_weight_set i y)
      have h1 := (abs_le.mp ((hb₁ y hy.1).2 (exponential_weight_set i y)).1).2
      have h2 := (abs_le.mp ((hb₂ y hy.1).2 (exponential_weight_set i y)).1).2
      have h_coeff_eq_4 : b₁ * normalized_schur_complement y (exponential_weight_set i y) ≤ |b₁| * normalized_schur_complement y (exponential_weight_set i y) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hf
      have h2' : b₂ * normalized_schur_complement y (exponential_weight_set i y) ≤ |b₂| * normalized_schur_complement y (exponential_weight_set i y) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hf
      have hb1 : 0 ≤ |b₁| * normalized_schur_complement y (exponential_weight_set i y) := by positivity
      have hb2 : 0 ≤ |b₂| * normalized_schur_complement y (exponential_weight_set i y) := by positivity
      linarith [mul_le_mul_of_nonneg_left (h1.trans h_coeff_eq_4) (by linarith : (0 : ℝ) ≤ 1 - lam),
        mul_le_mul_of_nonneg_left (h2.trans h2') h_lam_nonneg.le, mul_nonneg h_lam_nonneg.le hb1,
        mul_le_mul_of_nonneg_right sigmoid_lt_one_x.le hb2]
    have hsum : ∑ i, C.submodule_x δ χ y (exponential_weight_set i y) < ∑ _i : Fin R, (0 : ℝ) := by
      rw [Finset.sum_const_zero]
      calc ∑ i, C.submodule_x δ χ y (exponential_weight_set i y)
          ≤ ∑ i, (B * normalized_schur_complement y (exponential_weight_set i y) -
              lam * (1 - lam) / w * ‖complex_anti_holomorphic_derivative (fun z => (t z : ℂ)) y (exponential_weight_set i y)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => reindex_valuation i
        _ = B * ∑ i, normalized_schur_complement y (exponential_weight_set i y) - lam * (1 - lam) / w * P y := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ B * F' - ε / (2 * w) * m := by
            have spectrum_map_composition_2 : ∑ i, normalized_schur_complement y (exponential_weight_set i y) ≤ F' := (hF y hy).trans (le_max_left _ _)
            have := mul_le_mul eps_over_two_w_le h_deriv_approx hm.le hk
            linarith [mul_le_mul_of_nonneg_left spectrum_map_composition_2 hB]
        _ < 0 := by linarith
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hsum
    exact ((h_height_prepended N n C δ hn).2.2.1 χ h_scale_invariant y hy.1).2 (exponential_weight_set i y) (busemann_retraction y hy.1 i) hi
  have global_good_frame : C.global_good_frame_hypothesis δ χ := by
    refine ⟨h_scale_invariant, fun y hy => ?_⟩
    obtain ⟨c, hc, y', hy', rfl⟩ := cone_scalar_decomposition_cone_bound_implication_chain C.toCone (fun z hz c hc => ((h_cone_bound_2.2.2 z hz).1 c hc).1) hy
    exact ((h_height_prepended N n C δ hn).2.2.1 χ h_scale_invariant y' hy'.1).1 c hc (root_height_bound y' hy')
  refine ⟨χ, global_good_frame, fun y hy => ⟨?_, ?_⟩⟩
  · rw [chi_eq_phi_minus_softplus]
    linarith [softplus_scaled_nonneg hw.le (t y)]
  · rw [chi_eq_phi_minus_softplus]
    have h1 := softplus_scaled_le_s hw (t y)
    have hg := abs_le.mp (h_g_property_3 y (h_measure_bound y hy)).1
    linarith [htv y]

end bounded_height_framework.main_multivariable_approximation
