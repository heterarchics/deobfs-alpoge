import Mathlib
import Proofs.torus_fourier_convergence
import Proofs.fourier_coeff_integral

namespace invariant_function_structure.mellin_transform_zeta.mf_from_embedding_finsupp

open Complex MeasureTheory

theorem poisson_summation_multidim_gaussian_poisson_summation {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℂ) (hF : Continuous F)
    (C : ℝ) (hC : ∀ t, ‖F t‖ ≤ C * ∏ i, ((1 + |t i|) ^ 2)⁻¹)
    (hs : Summable fun n : ι → ℤ ↦
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I))
    (t : ι → ℝ) :
    ∑' k : ι → ℤ, F (t + fun i ↦ (k i : ℝ)) =
      ∑' n : ι → ℤ, (∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I)) *
        exp (((2 * Real.pi * ∑ i, (n i : ℝ) * t i : ℝ) : ℂ) * I) := by
  obtain ⟨-, P, hP⟩ := torus_fourier_series_convergence F hF C hC
  have hc : ∀ n, UnitAddTorus.mFourierCoeff (⇑P) n =
      ∫ u, F u * exp (-((2 * Real.pi * ∑ i, (n i : ℝ) * u i : ℝ) : ℂ) * I) :=
    fourier_coefficient_integral_formula F hF C hC P hP
  have hsum : Summable (UnitAddTorus.mFourierCoeff (⇑P)) := by
    rw [show UnitAddTorus.mFourierCoeff (⇑P) = _ from funext hc]
    exact hs
  have hx := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum
    (fun i ↦ (t i : UnitAddCircle))
  rw [hP] at hx
  rw [← hx.tsum_eq]
  congr 1
  funext n
  rw [hc n, smul_eq_mul]
  congr 1
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end invariant_function_structure.mellin_transform_zeta.mf_from_embedding_finsupp
