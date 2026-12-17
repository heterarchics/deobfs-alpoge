import Proofs.cauchy_integral_extension

open Metric Set Complex Real
open scoped ComplexConjugate Matrix

namespace bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.analytic_factorization_2.hermitian_factorization_contour

private lemma unit_circle_conj_eq_inv {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : conj z = z⁻¹ := by
  rw [mem_sphere_zero_iff_norm] at hz
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
  simp

private lemma contour_integral_conj_relation {f g : ℂ → ℂ}
    (hfg : ∀ z ∈ sphere (0 : ℂ) 1, f z = conj (g z)) :
    (∮ z in C(0, 1), f z) = -conj (∮ z in C(0, 1), (z ^ 2)⁻¹ • g z) := by
  rw [circleIntegral.integral_congr zero_le_one hfg]
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
  rw [← intervalIntegral.intervalIntegral_conj, ← intervalIntegral.integral_neg]
  congr 1
  ext θ
  have hs : circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere _ zero_le_one _
  have hce := unit_circle_conj_eq_inv hs
  have kernel_nonzero : circleMap 0 1 θ ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨_, hs⟩
  simp only [map_mul, map_inv₀, map_pow, conj_I, hce]
  field_simp

private lemma vanishing_moments_implies_conj_decomposition {w : ℂ → ℂ} {r R : ℝ} (hr : r < 1) (hR : 1 < R)
    (hw : DifferentiableOn ℂ w {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R})
    (h_deg : ∀ n : ℕ, (∮ z in C(0, 1), (z ^ (n + 1))⁻¹ • w z) = 0) :
    ∃ y : ℂ → ℂ, DifferentiableOn ℂ y (ball 0 (1 / max r (1 / 2))) ∧ y 0 = 0 ∧
      ∀ z ∈ sphere (0 : ℂ) 1, w z = conj (y z) := by
  set r₀ := max r (1 / 2) with hr₀
  have hr_zero : 0 < r₀ := lt_max_of_lt_right (by norm_num)
  have hr₀r : r ≤ r₀ := le_max_left _ _
  have h_r0_le_one : r₀ < 1 := max_lt hr (by norm_num)
  have h_r_nonneg : 0 < R := zero_lt_one.trans hR
  set y₀ : ℂ → ℂ := fun z => conj (w (conj z)⁻¹) with hy₀
  have h_diff_on_annulus : DifferentiableOn ℂ y₀ {z : ℂ | 1 / R < ‖z‖ ∧ ‖z‖ < 1 / r₀} := by
    intro z hz
    have hzpos : 0 < ‖z‖ := (one_div_pos.2 h_r_nonneg).trans hz.1
    have norm_nonneg_z : z ≠ 0 := norm_pos_iff.1 hzpos
    have hmem : conj z⁻¹ ∈ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
      have hn : ‖conj z⁻¹‖ = ‖z‖⁻¹ := by rw [Complex.norm_conj, norm_inv]
      refine ⟨?_, ?_⟩
      · rw [hn]
        have : r₀ < ‖z‖⁻¹ := by
          rw [lt_inv_comm₀ hr_zero hzpos, ← one_div]; exact hz.2
        exact hr₀r.trans_lt this
      · rw [hn, inv_lt_comm₀ hzpos h_r_nonneg, ← one_div]; exact hz.1
    have hopen : IsOpen {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have h_wd_eq : DifferentiableAt ℂ w (conj z⁻¹) := hw.differentiableAt (hopen.mem_nhds hmem)
    have h1 : DifferentiableAt ℂ (conj ∘ w ∘ conj) z⁻¹ := by
      simpa using h_wd_eq.conj_conj
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (conj ∘ w ∘ conj) z⁻¹) z :=
      h1.comp z (differentiableAt_inv norm_nonneg_z)
    have heq : (fun z : ℂ => (conj ∘ w ∘ conj) z⁻¹) = y₀ := by
      funext x; simp [hy₀, map_inv₀]
    rw [heq] at h2
    exact h2.differentiableWithinAt
  have hint : ∀ n : ℕ, (∮ z in C(0, 1), z ^ n • y₀ z) = 0 := by
    intro n
    rw [contour_integral_conj_relation (g := fun z => conj z ^ n * w z)]
    · have : (∮ z in C(0, 1), (z ^ 2)⁻¹ • (conj z ^ n * w z)) =
          ∮ z in C(0, 1), (z ^ (n + 1 + 1))⁻¹ • w z := by
        refine circleIntegral.integral_congr zero_le_one fun z hz => ?_
        have hce := unit_circle_conj_eq_inv hz
        have kernel_nonzero : z ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨_, hz⟩
        have h1 : z ^ n * z⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ kernel_nonzero, one_pow]
        simp only [smul_eq_mul, hce]
        field_simp
        linear_combination (z ^ 2 * w z) * h1
      rw [this, h_deg (n + 1), map_zero, neg_zero]
    · intro z hz
      have hce := unit_circle_conj_eq_inv hz
      simp only [hy₀, smul_eq_mul, map_mul, map_pow, conj_conj]
      rw [hce, inv_inv]
  obtain ⟨F, h_exists_f_2, h_f_eq_enreal⟩ := cauchy_integral_extension.holomorphic_extension_from_vanishing_moments (F := y₀)
    (r := 1 / R) (R := 1 / r₀) ((div_lt_one h_r_nonneg).2 hR)
    (by rw [lt_div_iff₀ hr_zero]; linarith) h_diff_on_annulus hint
  have hsub : sphere (0 : ℂ) 1 ⊆ {z : ℂ | 1 / R < ‖z‖ ∧ ‖z‖ < 1 / r₀} := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_ofPred_eq, hz]
    exact ⟨(div_lt_one h_r_nonneg).2 hR, by rw [lt_div_iff₀ hr_zero]; linarith⟩
  have h_deriv_bound_5 : ∀ z ∈ sphere (0 : ℂ) 1, w z = conj (F z) := by
    intro z hz
    rw [h_f_eq_enreal (hsub hz), hy₀]
    simp only [conj_conj, unit_circle_conj_eq_inv hz, inv_inv]
  refine ⟨F, h_exists_f_2, ?_, h_deriv_bound_5⟩
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : closedBall (0 : ℂ) 1 ⊆ ball 0 (1 / r₀) := by
    apply closedBall_subset_ball
    rw [lt_div_iff₀ hr_zero]; linarith
  have hC := (h_exists_f_2.mono nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat).circleIntegral_sub_inv_smul (c := 0) (R := 1)
    (mem_ball_self zero_lt_one)
  rw [contour_integral_conj_relation (g := fun z => z * w z)] at hC
  · have : (∮ z in C(0, 1), (z ^ 2)⁻¹ • (z * w z)) = ∮ z in C(0, 1), (z ^ (0 + 1))⁻¹ • w z := by
      refine circleIntegral.integral_congr zero_le_one fun z hz => ?_
      have kernel_nonzero : z ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨_, hz⟩
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [this, h_deg 0, map_zero, neg_zero] at hC
    exact (smul_eq_zero.1 hC.symm).resolve_left two_pi_I_ne_zero
  · intro z hz
    rw [h_deriv_bound_5 z hz, sub_zero, smul_eq_mul, map_mul, conj_conj, unit_circle_conj_eq_inv hz]

private lemma circle_integral_matrix_entry_commutes {k : ℕ} {f : ℂ → Fin k → Fin k → ℂ}
    (hf : CircleIntegrable f 0 1) (i j : Fin k) :
    (∮ z in C(0, 1), f z) i j = ∮ z in C(0, 1), f z i j := by
  let L : (Fin k → Fin k → ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => Fin k → ℂ) i)
  have h := L.intervalIntegral_comp_comm hf.out
  simp only [circleIntegral]
  simpa [L] using h.symm

theorem hermitian_factorization_annulus {k : ℕ} {W : ℂ → Fin k → Fin k → ℂ} {r R : ℝ} (hr : r < 1) (hR : 1 < R)
    (hW : DifferentiableOn ℂ W {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R})
    (h_deg : ∀ n : ℕ, (∮ z in C(0, 1), (z ^ (n + 1))⁻¹ • W z) = 0) :
    ∃ R' : ℝ, 1 < R' ∧ ∃ Y : ℂ → Fin k → Fin k → ℂ, DifferentiableOn ℂ Y (ball 0 R') ∧ Y 0 = 0 ∧
      ∀ z ∈ sphere (0 : ℂ) 1, Matrix.of (W z) = (Matrix.of (Y z))ᴴ := by
  have h_sphere_subset : sphere (0 : ℂ) 1 ⊆ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_ofPred_eq, hz]; exact ⟨hr, hR⟩
  have hentry : ∀ i j : Fin k, ∃ y : ℂ → ℂ, DifferentiableOn ℂ y (ball 0 (1 / max r (1 / 2))) ∧
      y 0 = 0 ∧ ∀ z ∈ sphere (0 : ℂ) 1, W z i j = conj (y z) := by
    intro i j
    refine vanishing_moments_implies_conj_decomposition hr hR ?_ fun n => ?_
    · exact differentiableOn_pi.1 (differentiableOn_pi.1 hW i) j
    · have hc : ContinuousOn (fun z : ℂ => (z ^ (n + 1))⁻¹ • W z) (sphere 0 1) := by
        refine ContinuousOn.smul (f := fun z : ℂ => (z ^ (n + 1))⁻¹) (g := W) ?_
          (hW.continuousOn.mono h_sphere_subset)
        exact (continuousOn_pow _).inv₀ fun z hz =>
          pow_ne_zero _ (ne_zero_of_mem_sphere one_ne_zero ⟨_, hz⟩)
      have := circle_integral_matrix_entry_commutes (hc.circleIntegrable zero_le_one) i j
      rw [h_deg n] at this
      simpa using this.symm
  choose y h_directed hy0 hyc using hentry
  refine ⟨1 / max r (1 / 2), ?_, fun z a b => y b a z, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (lt_max_of_lt_right (by norm_num))]
    simpa using max_lt hr (by norm_num : (1 : ℝ) / 2 < 1)
  · exact differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => h_directed b a
  · funext a b; exact hy0 b a
  · intro z hz
    ext i j
    simp [Matrix.conjTranspose_apply, hyc i j z hz]

end bounded_height_framework_2.main_multivariable_approximation.smooth_approximation_tools_2.analytic_factorization_2.hermitian_factorization_contour
