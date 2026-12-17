import Mathlib

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace ideal_saturation_main_theorems.spectral_sl2_analytic.weight_decomposition_proximity
variable {Z : Type} [MeasurableSpace Z] {ν : Measure Z}

theorem cons_bit {m g : Z → ℝ} (hm : Integrable m ν) (m0 : ∀ z, 0 ≤ m z) (h1 : Integrable (fun z => m z * g z) ν) (h2 : Integrable (fun z => m z * g z ^ 2) ν) :
    (∫ z, m z * g z ∂ν) ^ 2 ≤ (∫ z, m z ∂ν) * ∫ z, m z * g z ^ 2 ∂ν := by
  have := discrim_le_zero (a := ∫ z, m z ∂ν) (b := 2 * ∫ z, m z * g z ∂ν) (c := ∫ z, m z * g z ^ 2 ∂ν) fun t => by
    rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const, ← integral_add (hm.mul_const _) ((h1.const_mul _).mul_const _),
      ← integral_add ((hm.mul_const _).fun_add ((h1.const_mul _).mul_const _)) h2]
    exact integral_nonneg fun z => (mul_nonneg (m0 z) (sq_nonneg (t + g z))).trans_eq (by ring)
  rw [discrim] at this
  linarith

variable {n : ℕ} {φ : Z → Fin n → ℂ} (hφ : Measurable φ)
include hφ

theorem vandermonde_smul {F : Type} [TopologicalSpace F] {f : (Fin n → ℂ) → F} (hf : Continuous f) (y : Fin n → ℂ) : AEStronglyMeasurable (fun z => f (y - φ z)) ν :=
  hf.comp_aestronglyMeasurable (measurable_const.sub hφ).aestronglyMeasurable

theorem computable_binary_composition_computable_function_closure_5 [SFinite ν] {g u : (Fin n → ℂ) → ℝ} (hg : Continuous g) (cg : HasCompactSupport g) {m : Z → ℝ} (hm : Integrable m ν) (m0 : ∀ z, 0 ≤ m z) (u0 : ∀ y, 0 ≤ u y)
    (h : ∀ y, u y ≤ ∫ z, m z * g (y - φ z) ∂ν) : √(∫ y, u y ^ 2) ≤ (∫ z, m z ∂ν) * √(∫ y, g y ^ 2) := by
  have choice_I2_lower_bound : ∀ {g : (Fin n → ℂ) → ℝ}, Continuous g → HasCompactSupport g → ∀ y, Integrable (fun z => m z * g (y - φ z)) ν := fun hg cg y => by
    obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support cg
    exact (hm.mul_const C).mono' (hm.1.mul (vandermonde_smul hφ hg y)) (.of_forall fun z => by
      rw [norm_mul, Real.norm_of_nonneg (m0 z)]; exact mul_le_mul_of_nonneg_left (hC _) (m0 z))
  have c2 : HasCompactSupport fun y => g y ^ 2 := cg.comp_left (g := (· ^ 2)) (by simp)
  have choice_alpha_exponential_bound : Integrable fun y => g y ^ 2 := (hg.pow 2).integrable_of_hasCompactSupport c2
  have e : ∀ z, ∫ y, m z * g (y - φ z) ^ 2 = m z * ∫ y, g y ^ 2 := fun z => by
    rw [integral_const_mul, integral_sub_right_eq_self (fun y => g y ^ 2)]
  have choice_lower_bound : Integrable (Function.uncurry fun y z => m z * g (y - φ z) ^ 2) (volume.prod ν) :=
    (integrable_prod_iff' (hm.1.comp_snd.mul ((hg.pow 2).comp_aestronglyMeasurable (measurable_fst.sub (hφ.comp measurable_snd)).aestronglyMeasurable))).2
      ⟨.of_forall fun z => (choice_alpha_exponential_bound.comp_sub_right (φ z)).const_mul (m z), (hm.mul_const (∫ y, g y ^ 2)).congr (.of_forall fun z => (e z).symm.trans
        (integral_congr_ae (.of_forall fun y => (Real.norm_of_nonneg (mul_nonneg (m0 z) (sq_nonneg _))).symm)))⟩
  have M0 : 0 ≤ ∫ z, m z ∂ν := integral_nonneg m0
  rw [← Real.sqrt_mul_self M0, ← Real.sqrt_mul (mul_self_nonneg _)]
  refine Real.sqrt_le_sqrt ((integral_mono_of_nonneg (.of_forall fun y => sq_nonneg _) (choice_lower_bound.integral_prod_left.const_mul (∫ z, m z ∂ν)) (.of_forall fun y =>
    (pow_le_pow_left₀ (u0 y) (h y) 2).trans (cons_bit hm m0 (choice_I2_lower_bound hg cg y) (choice_I2_lower_bound (hg.pow 2) c2 y)))).trans_eq ?_)
  rw [integral_const_mul, mul_assoc]
  exact congrArg _ ((integral_integral_swap choice_lower_bound).trans ((integral_congr_ae (.of_forall e)).trans (integral_mul_const _ _)))

variable {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] {c : Z → F →L[ℝ] F'} (hc : Integrable c ν)
include hc

theorem shift_deriv {f : (Fin n → ℂ) → F} (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (y : Fin n → ℂ) : DifferentiableAt ℝ (fun y => ∫ z, c z (f (y - φ z)) ∂ν) y ∧
    ∀ X, fderiv ℝ (fun y => ∫ z, c z (f (y - φ z)) ∂ν) y X = ∫ z, c z (fderiv ℝ f (y - φ z) X) ∂ν := by
  have c1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support cf
  obtain ⟨C', hC'⟩ := c1.bounded_above_of_compact_support (cf.fderiv ℝ)
  have m1 : ∀ y, AEStronglyMeasurable (fun z => c z (f (y - φ z))) ν := fun y =>
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hc.1.prodMk (vandermonde_smul hφ hf.continuous y))
  have rho_inv_mul_eq_one : AEStronglyMeasurable (fun z => c z ∘L fderiv ℝ f (y - φ z)) ν :=
    isBoundedBilinearMap_comp.continuous.comp_aestronglyMeasurable (hc.1.prodMk (vandermonde_smul hφ c1 y))
  have box_scalar_multiple : ∀ z y, ‖c z ∘L fderiv ℝ f (y - φ z)‖ ≤ ‖c z‖ * C' := fun z y => ((c z).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hC' _) (norm_nonneg _))
  have h : HasFDerivAt (fun y => ∫ z, c z (f (y - φ z)) ∂ν) (∫ z, c z ∘L fderiv ℝ f (y - φ z) ∂ν) y :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun y z => c z ∘L fderiv ℝ f (y - φ z)) (bound := fun z => ‖c z‖ * C') univ_mem (.of_forall m1)
      ((hc.norm.mul_const C).mono' (m1 y) (.of_forall fun z => (c z).le_opNorm_of_le (hC _))) rho_inv_mul_eq_one (.of_forall fun z y _ => box_scalar_multiple z y) (hc.norm.mul_const C')
      (.of_forall fun z y _ => (c z).hasFDerivAt.comp y ((hasFDerivAt_comp_sub (φ z)).2 (hf.differentiable (by simp) _).hasFDerivAt))
  exact ⟨h.differentiableAt, fun X => by
    rw [h.fderiv, ContinuousLinearMap.integral_apply ((hc.norm.mul_const C').mono' rho_inv_mul_eq_one (.of_forall fun z => box_scalar_multiple z y))]
    rfl⟩

theorem mollified_smooth {f : (Fin n → ℂ) → F} (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) : ContDiff ℝ ∞ fun y => ∫ z, c z (f (y - φ z)) ∂ν := by
  refine contDiff_infty.2 fun k => ?_
  induction k generalizing f with
  | zero => exact contDiff_zero.2 (Differentiable.continuous fun y => (shift_deriv hφ hc hf cf y).1)
  | succ k ih =>
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_fderiv_apply.2 ⟨fun y => (shift_deriv hφ hc hf cf y).1, fun h => by simp at h, fun X => ?_⟩
    simp only [fun y => (shift_deriv hφ hc hf cf y).2 X]
    exact ih (f := fun y => fderiv ℝ f y X) ((hf.fderiv_right (le_of_eq rfl)).clm_apply contDiff_const) (cf.fderiv_apply ℝ X)

omit hφ hc [CompleteSpace F'] in
theorem support_function_set {f : (Fin n → ℂ) → F} {K : Set (Fin n → ℂ)} (h : ∀ y ∉ K, f y = 0) {ε : ℝ} (hε : ∀ᵐ z ∂ν, c z ≠ 0 → ‖φ z‖ ≤ ε) :
    ∀ y ∉ cthickening ε K, ∫ z, c z (f (y - φ z)) ∂ν = 0 := fun y hy => integral_eq_zero_of_ae (hε.mono fun z hz => by
  by_cases e : c z = 0
  · simp [e]
  · exact (congrArg (c z) (h _ fun k => hy (mem_cthickening_of_dist_le y _ ε K k (by simpa [dist_eq_norm] using hz e)))).trans (map_zero _))

end ideal_saturation_main_theorems.spectral_sl2_analytic.weight_decomposition_proximity
