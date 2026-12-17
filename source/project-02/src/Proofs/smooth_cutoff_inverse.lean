import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace smooth_cutoff_inverse

open Filter Topology Metric
open scoped ContDiff

def borel_step (w : ℂ) : ℝ := Real.smoothTransition (8 * ‖w‖ ^ 2 - 1)

def make_instance (w : ℂ) : ℂ := -((borel_step w : ℂ) * w⁻¹)

lemma smooth_cutoff_vanishes_near_zero {w : ℂ} (hw : ‖w‖ ^ 2 < 1 / 8) : borel_step w = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma smooth_cutoff_is_one_large {w : ℂ} (hw : 1 / 2 ≤ ‖w‖) : borel_step w = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

lemma smooth_cutoff_contdiff : ContDiff ℝ ∞ borel_step :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)

lemma corrected_inverse_contdiff : ContDiff ℝ ∞ make_instance := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = 0
  · have hU : IsOpen {u : ℂ | ‖u‖ ^ 2 < 1 / 8} :=
      isOpen_lt (continuous_norm.pow 2) continuous_const
    have hmem : w ∈ {u : ℂ | ‖u‖ ^ 2 < 1 / 8} := by simp [hw]
    have homogeneous_form_eval_diophantine_approximation_main_2 : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝 w] make_instance := by
      filter_upwards [hU.mem_nhds hmem] with u hu
      simp [make_instance, smooth_cutoff_vanishes_near_zero hu]
    exact contDiffAt_const.congr_of_eventuallyEq homogeneous_form_eval_diophantine_approximation_main_2.symm
  · have h1 : ContDiffAt ℝ ∞ (fun u : ℂ => (borel_step u : ℂ)) w :=
      (Complex.ofRealCLM.contDiff.comp smooth_cutoff_contdiff).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun u : ℂ => u⁻¹) w := contDiffAt_inv ℝ hw
    exact (h1.mul h2).neg

lemma scaled_corrected_inverse_contdiff (ε : ℝ) : ContDiff ℝ ∞ (fun z : ℂ => ε⁻¹ • make_instance (ε⁻¹ • z)) :=
  (corrected_inverse_contdiff.comp (contDiff_const_smul ε⁻¹)).const_smul ε⁻¹

lemma corrected_inverse_identity (w : ℂ) : 1 + w * make_instance w = ((1 - borel_step w : ℝ) : ℂ) := by
  by_cases hw : w = 0
  · subst hw
    have : borel_step 0 = 0 := smooth_cutoff_vanishes_near_zero (by simp)
    simp [make_instance, this]
  · simp only [make_instance]
    have : w * -((borel_step w : ℂ) * w⁻¹) = -(borel_step w : ℂ) := by field_simp
    rw [this]; push_cast; ring

lemma corrected_inverse_derivative_vanishes {w : ℂ} (hw : 1 / 2 < ‖w‖) : main_multivariable_approximation.complex_holomorphic_derivative make_instance w 1 = 0 := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw; linarith
  have hU : IsOpen {u : ℂ | 1 / 2 < ‖u‖} := isOpen_lt continuous_const continuous_norm
  have homogeneous_form_eval_diophantine_approximation_main_2 : make_instance =ᶠ[𝓝 w] fun u => -u⁻¹ := by
    filter_upwards [hU.mem_nhds hw] with u hu
    simp [make_instance, smooth_cutoff_is_one_large (le_of_lt hu)]
  have hd : HasFDerivAt (𝕜 := ℝ) (fun u : ℂ => -u⁻¹)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(-(w ^ 2)⁻¹))).restrictScalars ℝ) w :=
    ((hasDerivAt_inv hw0).neg).hasFDerivAt.restrictScalars ℝ
  rw [main_multivariable_approximation.complex_holomorphic_derivative, homogeneous_form_eval_diophantine_approximation_main_2.fderiv_eq, hd.fderiv]
  simp
  ring_nf
  simp [Complex.I_sq]

lemma corrected_inverse_derivative_bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ w, ‖main_multivariable_approximation.complex_holomorphic_derivative make_instance w 1‖ ≤ B := by
  have hc : Continuous fun w => fderiv ℝ make_instance w :=
    corrected_inverse_contdiff.continuous_fderiv (by simp)
  have hg : Continuous fun w => main_multivariable_approximation.complex_holomorphic_derivative make_instance w 1 := by
    unfold main_multivariable_approximation.complex_holomorphic_derivative
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun w => ?_⟩
  by_cases hw : ‖w‖ ≤ 1
  · exact (hC w (by simpa using hw)).trans (le_max_left _ _)
  · rw [corrected_inverse_derivative_vanishes (by linarith)]; simp

end smooth_cutoff_inverse

theorem smooth_cutoff_inverse : base_implies_target_d := by
  intro _
  obtain ⟨B, hB0, hB⟩ := main_implication_framework.smooth_cutoff_inverse.corrected_inverse_derivative_bounded
  refine ⟨B, fun ε hε => ⟨fun z => ε⁻¹ • main_implication_framework.smooth_cutoff_inverse.make_instance (ε⁻¹ • z), ?_, fun z => ?_⟩⟩
  · exact main_implication_framework.smooth_cutoff_inverse.scaled_corrected_inverse_contdiff ε
  have key : 1 + z * (ε⁻¹ • main_implication_framework.smooth_cutoff_inverse.make_instance (ε⁻¹ • z))
      = ((1 - main_implication_framework.smooth_cutoff_inverse.borel_step (ε⁻¹ • z) : ℝ) : ℂ) := by
    rw [mul_smul_comm, ← smul_mul_assoc, main_implication_framework.smooth_cutoff_inverse.corrected_inverse_identity]
  have hm := (main_implication_framework.smooth_cutoff_inverse.corrected_inverse_contdiff.differentiable (by simp) (ε⁻¹ • z)).hasFDerivAt
  have hi : HasFDerivAt (fun x : ℂ => ε⁻¹ • x) (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).const_smul ε⁻¹
  have hh : HasFDerivAt (fun z => ε⁻¹ • main_implication_framework.smooth_cutoff_inverse.make_instance (ε⁻¹ • z))
      (ε⁻¹ • (fderiv ℝ main_implication_framework.smooth_cutoff_inverse.make_instance (ε⁻¹ • z)).comp
        (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z :=
    (hm.comp z hi).const_smul ε⁻¹
  have hd : main_multivariable_approximation.complex_holomorphic_derivative (fun z => ε⁻¹ • main_implication_framework.smooth_cutoff_inverse.make_instance (ε⁻¹ • z)) z 1
      = ((ε⁻¹) ^ 2 : ℝ) • main_multivariable_approximation.complex_holomorphic_derivative main_implication_framework.smooth_cutoff_inverse.make_instance (ε⁻¹ • z) 1 := by
    rw [main_multivariable_approximation.complex_holomorphic_derivative, main_multivariable_approximation.complex_holomorphic_derivative, hh.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul]
    simp only [Complex.real_smul]
    push_cast
    ring
  refine ⟨?_, ?_, fun hz => ?_⟩
  · rw [key, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h0 := Real.smoothTransition.nonneg (8 * ‖ε⁻¹ • z‖ ^ 2 - 1)
    have h1 := Real.smoothTransition.le_one (8 * ‖ε⁻¹ • z‖ ^ 2 - 1)
    simp only [main_implication_framework.smooth_cutoff_inverse.borel_step]
    constructor <;> linarith
  · rw [hd, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (ε⁻¹) ^ 2 * ‖main_multivariable_approximation.complex_holomorphic_derivative main_implication_framework.smooth_cutoff_inverse.make_instance (ε⁻¹ • z) 1‖ ≤ (ε⁻¹) ^ 2 * B := by
          gcongr; exact hB _
      _ = B / ε ^ 2 := by field_simp
  · rw [key, main_implication_framework.smooth_cutoff_inverse.smooth_cutoff_is_one_large]
    · simp
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [le_inv_mul_iff₀ hε]
      linarith

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
