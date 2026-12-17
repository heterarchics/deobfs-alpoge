module
public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
noncomputable section
namespace entropy_decomposition_determinant.gaussian_triangular_measure_convergence

theorem nonneg_quadratic_form_factorization {a b c : ℝ} (h : ∀ s t : ℝ, 0 ≤ s ^ 2 * a + 2 * s * t * b + t ^ 2 * c) :
    ∃ p q r : ℝ, p ^ 2 = a ∧ p * q = b ∧ q ^ 2 + r ^ 2 = c := by
  have ha : 0 ≤ a := by simpa using h 1 0
  have hc : 0 ≤ c := by simpa using h 0 1
  rcases ha.eq_or_lt with ha0 | h_a_pos
  · subst ha0
    have hb : b = 0 := by
      by_contra hb
      have : (0 : ℝ) ≤ -1 := by convert h (-(c + 1) / (2 * b)) 1 using 1; field_simp; ring
      linarith
    exact ⟨0, 0, √c, by simp, by simp [hb], by simp [Real.sq_sqrt hc]⟩
  · have hd : 0 ≤ c - b ^ 2 / a := by convert h (-b / a) 1 using 1; field_simp; ring
    refine ⟨√a, b / √a, √(c - b ^ 2 / a), Real.sq_sqrt ha, by field_simp [(Real.sqrt_pos.2
        h_a_pos).ne'], ?_⟩
    rw [div_pow, Real.sq_sqrt ha, Real.sq_sqrt hd]
    ring

theorem strong_dual_linear_expansion_gaussian_triangular_measure_convergence_3 (L : StrongDual ℝ (ℝ × ℝ)) (z : ℝ × ℝ) : L z = L (1, 0) * z.1 + L (0, 1) * z.2 := by
  conv_lhs => rw [show z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

section Moments
variable {μ : Measure (ℝ × ℝ)}

theorem memLp_of_strong_dual (h2 : MemLp id 2 μ) (L : StrongDual ℝ (ℝ × ℝ)) : MemLp L 2 μ :=
  h2.continuousLinearMap_comp L

theorem integral_expansion_linear_combination (h2 : MemLp id 2 μ) (s t : ℝ) :
    ∫ z, (s * z.1 + t * z.2) ^ 2 ∂μ =
      s ^ 2 * ∫ z, z.1 ^ 2 ∂μ + 2 * s * t * ∫ z, z.1 * z.2 ∂μ + t ^ 2 * ∫ z, z.2 ^ 2 ∂μ := by
  have h1 : MemLp (fun z : ℝ × ℝ => z.1) 2 μ := memLp_of_strong_dual h2 (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have h2' : MemLp (fun z : ℝ × ℝ => z.2) 2 μ := memLp_of_strong_dual h2 (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have y2_lower_bound_by_one : Integrable (fun z : ℝ × ℝ => z.1 * z.2) μ := h1.integrable_mul h2'
  have choice_complex_inequality := h1.integrable_sq
  have e : (fun z : ℝ × ℝ => (s * z.1 + t * z.2) ^ 2) =
      fun z => (s ^ 2 * z.1 ^ 2 + 2 * s * t * (z.1 * z.2)) + t ^ 2 * z.2 ^ 2 := by
    funext z; ring
  rw [e, integral_add ?_ (h2'.integrable_sq.const_mul _), integral_add (choice_complex_inequality.const_mul _)
    (y2_lower_bound_by_one.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
  exact (choice_complex_inequality.const_mul _).add (y2_lower_bound_by_one.const_mul _)

theorem memLp_continuous_linear_growth [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hf : Continuous f) (hC : ∀ z, |f z| ≤ C * (1 + ‖z‖)) : MemLp f 2 μ := by
  have hg : MemLp (fun z : ℝ × ℝ => 1 + ‖z‖) 2 μ := (memLp_const (1 : ℝ)).add h2.norm
  refine hg.of_le_mul (c := C) hf.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact hC z

theorem integral_bound_linear_growth [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) {f : ℝ × ℝ → ℝ} {C : ℝ}
    (hf : Continuous f) (hC : ∀ z, |f z| ≤ C * (1 + ‖z‖)) :
    ∫ z, f z ^ 2 ∂μ ≤ 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ)) := by
  have choice_complex_inequality : Integrable (fun z : ℝ × ℝ => z.1 ^ 2) μ :=
    (memLp_of_strong_dual h2 (ContinuousLinearMap.fst ℝ ℝ ℝ)).integrable_sq
  have q2_le_lambda_exponential_bound : Integrable (fun z : ℝ × ℝ => z.2 ^ 2) μ :=
    (memLp_of_strong_dual h2 (ContinuousLinearMap.snd ℝ ℝ ℝ)).integrable_sq
  have existence_special_eigenvector (z : ℝ × ℝ) : f z ^ 2 ≤ 2 * C ^ 2 * (1 + (z.1 ^ 2 + z.2 ^ 2)) := by
    have hn : ‖z‖ ^ 2 ≤ z.1 ^ 2 + z.2 ^ 2 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases max_choice |z.1| |z.2| with hh | hh <;> rw [hh, sq_abs] <;> nlinarith
    have hf2 := mul_self_le_mul_self (abs_nonneg (f z)) (hC z)
    rw [abs_mul_abs_self] at hf2
    nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg (1 - ‖z‖)),
      mul_le_mul_of_nonneg_left hn (sq_nonneg C)]
  have y2_lower_bound_by_one : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2) μ := choice_complex_inequality.add q2_le_lambda_exponential_bound
  calc ∫ z, f z ^ 2 ∂μ ≤ ∫ z, 2 * C ^ 2 * (1 + (z.1 ^ 2 + z.2 ^ 2)) ∂μ :=
        integral_mono (memLp_continuous_linear_growth h2 hf hC).integrable_sq
          (((integrable_const (1 : ℝ)).add y2_lower_bound_by_one).const_mul _) existence_special_eigenvector
    _ = 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ)) := by
        rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) y2_lower_bound_by_one, integral_add choice_complex_inequality q2_le_lambda_exponential_bound]
        simp

end Moments

section Normal
variable (p q r : ℝ)

def partial_unit_update : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (p • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (q • ContinuousLinearMap.fst ℝ ℝ ℝ + r •
      ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem triangular_linear_map_apply (z : ℝ × ℝ) : partial_unit_update p q r z = (p * z.1, q * z.1 + r * z.2) := by
  simp [partial_unit_update]

def gaussian_triangular_measure : Measure (ℝ × ℝ) := ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (partial_unit_update p q r)

instance : IsGaussian (gaussian_triangular_measure p q r) := by
  unfold gaussian_triangular_measure; infer_instance

theorem gaussian_triangular_memLp_id : MemLp id 2 (gaussian_triangular_measure p q r) := IsGaussian.memLp_two_id

theorem linear_transform_gaussian_integral {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ z, f z ∂gaussian_triangular_measure p q r =
      ∫ z, f (p * z.1, q * z.1 + r * z.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  rw [gaussian_triangular_measure, integral_map (partial_unit_update p q r).continuous.aemeasurable hf.aestronglyMeasurable]
  simp only [triangular_linear_map_apply]

theorem char_fun_standard_gaussian (L : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 1) L = cexp (-((L 1 ^ 2 : ℝ) / 2)) := by
  have e (x : ℝ) : L x = L 1 * x := by simpa [mul_comm] using L.map_smul x 1
  have eval_shifted : (fun v : ℝ => cexp (L v * I)) = fun v : ℝ => cexp (((L 1 : ℝ) : ℂ) * (v : ℂ) * I) := by
    funext v; rw [e v]; push_cast; rfl
  rw [charFunDual_apply, eval_shifted, ← charFun_apply_real, charFun_gaussianReal]
  congr 1
  push_cast
  ring

theorem char_fun_transformed_gaussian (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (gaussian_triangular_measure p q r) L =
      cexp (-(((L (1, 0) * p + L (0, 1) * q) ^ 2 + (L (0, 1) * r) ^ 2 : ℝ) / 2)) := by
  rw [gaussian_triangular_measure, charFunDual_map, charFunDual_prod, char_fun_standard_gaussian,
    char_fun_standard_gaussian, ← Complex.exp_add]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, triangular_linear_map_apply, mul_one, mul_zero, add_zero, zero_add]
  rw [strong_dual_linear_expansion_gaussian_triangular_measure_convergence_3 L (p, q), strong_dual_linear_expansion_gaussian_triangular_measure_convergence_3 L (0, r)]
  dsimp only
  congr 1
  push_cast
  ring

end Normal

end entropy_decomposition_determinant.gaussian_triangular_measure_convergence
