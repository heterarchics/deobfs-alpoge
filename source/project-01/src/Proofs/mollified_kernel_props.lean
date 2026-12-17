import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework_2.main_multivariable_approximation.mollified_kernel

variable {n : ℕ}

def mollified_kernel_2 (ρ : complex_vector_main_multivariable_approximation n → ℝ) (s : ℝ) (y x : complex_vector_main_multivariable_approximation n) : ℝ := (s ^ (2 * n))⁻¹ * ρ (s⁻¹ • (x - y))

def mollified_function_mollified_kernel (ρ : complex_vector_main_multivariable_approximation n → ℝ) (s : ℝ) (f : complex_vector_main_multivariable_approximation n → ℂ) (y : complex_vector_main_multivariable_approximation n) : ℂ :=
  ∫ x, mollified_kernel_2 ρ s y x • f x

theorem mollified_kernel_nonneg {ρ : complex_vector_main_multivariable_approximation n → ℝ} (hρ : mollifier_structure_spectral_sl2_analytic ρ) (s : ℝ) (y x : complex_vector_main_multivariable_approximation n) :
    0 ≤ mollified_kernel_2 ρ s y x :=
  mul_nonneg (inv_nonneg.2 ((even_two_mul n).pow_nonneg s)) (hρ.2.1 _)

theorem mollified_kernel_compact_support {ρ : complex_vector_main_multivariable_approximation n → ℝ} (hρ : mollifier_structure_spectral_sl2_analytic ρ) {s : ℝ} (hs : 0 < s) {y x : complex_vector_main_multivariable_approximation n}
    (h : s ≤ dist x y) : mollified_kernel_2 ρ s y x = 0 := by
  by_contra kernel_nonzero
  have h0 : ρ (s⁻¹ • (x - y)) ≠ 0 := fun h0 => kernel_nonzero (by simp [mollified_kernel_2, h0])
  have hm := hρ.2.2.1 (subset_tsupport _ h0)
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs] at hm
  rw [dist_eq_norm] at h
  have := (inv_mul_lt_iff₀ hs).1 hm
  linarith

theorem mollified_kernel_symm {ρ : complex_vector_main_multivariable_approximation n → ℝ} (hρ : mollifier_structure_spectral_sl2_analytic ρ) (s : ℝ) (y x : complex_vector_main_multivariable_approximation n) :
    mollified_kernel_2 ρ s y x = mollified_kernel_2 ρ s x y := by
  have h := hρ.2.2.2.2 (-1) (s⁻¹ • (x - y)) (by simp)
  rw [neg_one_smul, ← smul_neg, neg_sub] at h
  simp [mollified_kernel_2, h]

theorem mollified_kernel_continuous {ρ : complex_vector_main_multivariable_approximation n → ℝ} (hρ : mollifier_structure_spectral_sl2_analytic ρ) (s : ℝ) :
    Continuous fun p : complex_vector_main_multivariable_approximation n × complex_vector_main_multivariable_approximation n => mollified_kernel_2 ρ s p.1 p.2 :=
  continuous_const.mul (hρ.1.continuous.comp
    ((continuous_snd.sub continuous_fst).const_smul s⁻¹))

theorem mollified_kernel_bounded {ρ : complex_vector_main_multivariable_approximation n → ℝ} (hρ : mollifier_structure_spectral_sl2_analytic ρ) (s : ℝ) :
    ∃ C, ∀ y x, mollified_kernel_2 ρ s y x ≤ C := by
  have hcs : HasCompactSupport ρ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall)
  obtain ⟨C, hC⟩ := hρ.1.continuous.bddAbove_range_of_hasCompactSupport hcs
  refine ⟨(s ^ (2 * n))⁻¹ * C, fun y x => ?_⟩
  exact mul_le_mul_of_nonneg_left (hC ⟨_, rfl⟩) (inv_nonneg.2 ((even_two_mul n).pow_nonneg s))

theorem mollified_integral_change_of_vars {ρ : complex_vector_main_multivariable_approximation n → ℝ} {s : ℝ} (hs : 0 < s) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : complex_vector_main_multivariable_approximation n → E) (y : complex_vector_main_multivariable_approximation n) :
    ∫ x, mollified_kernel_2 ρ s y x • f x = ∫ ζ, ρ ζ • f (y + s • ζ) := by
  set G : complex_vector_main_multivariable_approximation n → E := fun w => mollified_kernel_2 ρ s y (y + w) • f (y + w) with hG
  have hfin : Module.finrank ℝ (complex_vector_main_multivariable_approximation n) = 2 * n := by
    rw [Module.finrank_pi_fintype, Complex.finrank_real_complex]; simp [mul_comm]
  have house_pow_le_pow_house : 0 < s ^ (2 * n) := pow_pos hs _
  have key : ∀ ζ : complex_vector_main_multivariable_approximation n, ρ ζ • f (y + s • ζ) = (s ^ (2 * n)) • G (s • ζ) := by
    intro ζ
    simp only [hG, mollified_kernel_2, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [← mul_assoc, mul_inv_cancel₀ house_pow_le_pow_house.ne', one_mul]
  have h1 : ∫ x, mollified_kernel_2 ρ s y x • f x = ∫ w, G w := (integral_add_left_eq_self _ y).symm
  rw [h1, integral_congr_ae (Eventually.of_forall key), integral_smul,
    Measure.integral_comp_smul, hfin, smul_smul, abs_of_pos (inv_pos.2 house_pow_le_pow_house), mul_inv_cancel₀ house_pow_le_pow_house.ne',
    one_smul]

theorem mollified_kernel_integrates_to_one {ρ : complex_vector_main_multivariable_approximation n → ℝ} (hρ : mollifier_structure_spectral_sl2_analytic ρ) {s : ℝ} (hs : 0 < s) (y : complex_vector_main_multivariable_approximation n) :
    ∫ x, mollified_kernel_2 ρ s y x = 1 := by
  have := mollified_integral_change_of_vars (ρ := ρ) hs (fun _ => (1 : ℝ)) y
  simp only [smul_eq_mul, mul_one] at this
  rw [this, hρ.2.2.2.1]

theorem mollified_kernel_commutativity {ρ : complex_vector_main_multivariable_approximation n → ℝ} (s t : ℝ) (y x : complex_vector_main_multivariable_approximation n) :
    ∫ z, mollified_kernel_2 ρ t y z * mollified_kernel_2 ρ s z x = ∫ z, mollified_kernel_2 ρ s y z * mollified_kernel_2 ρ t z x := by
  rw [← integral_sub_left_eq_self _ volume (y + x)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have e1 : y + x - z - y = x - z := by abel
  have e2 : x - (y + x - z) = z - y := by abel
  simp only [mollified_kernel_2, e1, e2]
  ring

end bounded_height_framework_2.main_multivariable_approximation.mollified_kernel
