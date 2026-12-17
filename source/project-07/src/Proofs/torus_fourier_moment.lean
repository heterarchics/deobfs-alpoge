module
public import Proofs.fourier_sphere_moment_bounds

public section

namespace bounded_height_framework.divisor_bound_lattice_geometry.hensel_lift_transcendence

open UnitAddTorus MeasureTheory bounded_height_framework.divisor_bound_lattice_geometry
open scoped ComplexConjugate

namespace fourier_orthogonality

private noncomputable def unit_add_torus_product_measure (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

private theorem volume_eq_product_haar (d : ℕ) :
    (volume : Measure (UnitAddTorus (Fin d))) = unit_add_torus_product_measure d := by
  rw [volume_pi, unit_add_torus_product_measure]
  congr 1
  funext _
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private theorem fourier_orthogonality_2 (d : ℕ) (m : Fin d → ℤ) :
    ∫ t, mFourier m t ∂unit_add_torus_product_measure d = if m = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin d))) 0 m
  simp only [ContinuousMap.inner_toLp, mFourier_zero, ContinuousMap.one_apply, map_one, mul_one] at h
  have e : (if m = 0 then (1 : ℂ) else 0) = if 0 = m then 1 else 0 := by simp [eq_comm]
  rw [e, ← h]
  rfl

private theorem fourth_power_expansion_pointwise {d : ℕ} (s : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) :
    ((‖∑ x ∈ s, a x * mFourier x t‖ ^ 4 : ℝ) : ℂ) =
      ∑ x₁ ∈ s, ∑ x₂ ∈ s, ∑ x₃ ∈ s, ∑ x₄ ∈ s,
        a x₁ * a x₂ * conj (a x₃) * conj (a x₄) * mFourier (x₁ + x₂ + -x₃ + -x₄) t := by
  set f := ∑ x ∈ s, a x * mFourier x t
  have hc : conj f = ∑ x ∈ s, conj (a x) * mFourier (-x) t := by
    simp only [f, map_sum, map_mul, mFourier_neg]
  have h4 : ((‖f‖ ^ 4 : ℝ) : ℂ) = conj f * conj f * f * f := by
    have := Complex.mul_conj' f
    push_cast
    linear_combination (-(f * conj f + (‖f‖ : ℂ) ^ 2)) * this
  rw [h4, hc]
  simp only [f, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
    Finset.sum_congr rfl fun x₃ _ => Finset.sum_congr rfl fun x₄ _ => ?_
  rw [mFourier_add, mFourier_add, mFourier_add]
  ring

private theorem fourier_scalar_integrable (d : ℕ) (c : ℂ) (k : Fin d → ℤ) :
    Integrable (fun t => c * mFourier k t) (unit_add_torus_product_measure d) := by
  have : IsProbabilityMeasure (unit_add_torus_product_measure d) := by rw [unit_add_torus_product_measure]; infer_instance
  exact ((mFourier k).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).const_mul c

private theorem fourth_power_integral (d : ℕ) (s : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    ((∫ t, ‖∑ x ∈ s, a x * mFourier x t‖ ^ 4 : ℝ) : ℂ) =
      ∑ x₁ ∈ s, ∑ x₂ ∈ s, ∑ x₃ ∈ s, ∑ x₄ ∈ s,
        a x₁ * a x₂ * conj (a x₃) * conj (a x₄) * if x₁ + x₂ + -x₃ + -x₄ = 0 then 1 else 0 := by
  have hi := fourier_scalar_integrable d
  refine integral_ofReal.symm.trans ?_
  rw [volume_eq_product_haar]
  refine (integral_congr_ae (g := fun t => ∑ x₁ ∈ s, ∑ x₂ ∈ s, ∑ x₃ ∈ s, ∑ x₄ ∈ s,
      a x₁ * a x₂ * conj (a x₃) * conj (a x₄) * mFourier (x₁ + x₂ + -x₃ + -x₄) t)
    (Filter.Eventually.of_forall fun t => fourth_power_expansion_pointwise s a t)).trans ?_
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun _ _ => hi _ _]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hi _ _]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hi _ _]
  refine Finset.sum_congr rfl fun x₃ _ => ?_
  rw [integral_finsetSum _ fun _ _ => hi _ _]
  refine Finset.sum_congr rfl fun x₄ _ => ?_
  rw [integral_const_mul, fourier_orthogonality_2]

private theorem fourier_term_bound {d : ℕ} (a : (Fin d → ℤ) → ℂ) (x₁ x₂ x₃ x₄ : Fin d → ℤ)
    {_ : Decidable (x₁ + x₂ = x₃ + x₄)} :
    ‖a x₁ * a x₂ * conj (a x₃) * conj (a x₄) * if x₁ + x₂ + -x₃ + -x₄ = 0 then (1 : ℂ) else 0‖ ≤
      if x₁ + x₂ = x₃ + x₄ then ‖a x₁‖ * ‖a x₂‖ * ‖a x₃‖ * ‖a x₄‖ else 0 := by
  have e : x₁ + x₂ + -x₃ + -x₄ = 0 ↔ x₁ + x₂ = x₃ + x₄ := by
    rw [show x₁ + x₂ + -x₃ + -x₄ = x₁ + x₂ - (x₃ + x₄) by abel, sub_eq_zero]
  by_cases h : x₁ + x₂ = x₃ + x₄
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (e.mpr h)), ite_eq_left_of_eq_true _ _ (eq_true h), mul_one, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt e.mp h)), ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero, norm_zero]

end fourier_orthogonality

open fourier_orthogonality in
theorem fourier_fourth_moment_bound_main : fourier_orthogonality := by
  intro d n a
  have h0 : 0 ≤ ∫ t, ‖fourier_partial_sum d n a t‖ ^ 4 := integral_nonneg fun _ => by positivity
  calc ∫ t, ‖fourier_partial_sum d n a t‖ ^ 4 = ‖((∫ t, ‖fourier_partial_sum d n a t‖ ^ 4 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg h0]
    _ ≤ additive_energy d n a := by
        simp only [fourier_partial_sum]
        rw [fourth_power_integral, additive_energy, quadruple_sum_with_relation]
        exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun x₁ _ => (norm_sum_le _ _).trans <|
          Finset.sum_le_sum fun x₂ _ => (norm_sum_le _ _).trans <| Finset.sum_le_sum fun x₃ _ =>
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun x₄ _ => fourier_term_bound a x₁ x₂ x₃ x₄

end bounded_height_framework.divisor_bound_lattice_geometry.hensel_lift_transcendence
