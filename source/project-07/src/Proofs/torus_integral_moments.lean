module

public import Proofs.cubic_moment_bounds
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds
open UnitAddTorus MeasureTheory

namespace torus_integration

theorem fourier_character_formula (k : ℤ) (x t : ℝ) :
    mFourier ![k, k ^ 3] ((MeasurableEquiv.piFinTwo fun _ => UnitAddCircle).symm
        ((x : UnitAddCircle), (t : UnitAddCircle))) =
      Complex.exp (2 * Real.pi * Complex.I * (k * x + k ^ 3 * t)) := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two]
  simp [MeasurableEquiv.piFinTwo]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem continuous_torus_function_integrable {f : UnitAddTorus (Fin 2) → ℝ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem torus_integral_as_iterated_integral {f : UnitAddTorus (Fin 2) → ℝ} (hf : Continuous f) :
    ∫ z, f z = ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      f ((MeasurableEquiv.piFinTwo fun _ => UnitAddCircle).symm ((x : UnitAddCircle), (t : UnitAddCircle))) := by
  set e := MeasurableEquiv.piFinTwo fun _ : Fin 2 => UnitAddCircle
  have hp : MeasurePreserving e.symm volume volume := (volume_preserving_piFinTwo _).symm
  rw [← hp.integral_comp' f]
  have hi : Integrable (fun p => f (e.symm p)) :=
    (hp.integrable_comp_emb e.symm.measurableEmbedding).mpr (continuous_torus_function_integrable hf)
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  have h1 : ∀ u : UnitAddCircle, ∫ v, f (e.symm (u, v)) = ∫ t in (0 : ℝ)..1, f (e.symm (u, (t : UnitAddCircle))) :=
    fun u => by simpa using (UnitAddCircle.intervalIntegral_preimage 0 fun v => f (e.symm (u, v))).symm
  simp_rw [h1]
  simpa using (UnitAddCircle.intervalIntegral_preimage 0
    fun u => ∫ t in (0 : ℝ)..1, f (e.symm (u, (t : UnitAddCircle)))).symm

theorem trig_sum_continuous (I : Finset ℤ) (a : ℤ → ℂ) : Continuous (fourier_sum_cubic I a) := by
  unfold fourier_sum_cubic
  fun_prop

end torus_integration

theorem eighth_moment_integral_identity_cubic_moment_bounds_2 : torus_integration := by
  intro N a
  rw [torus_integration.torus_integral_as_iterated_integral (f := fun z => ‖fourier_sum_cubic (Finset.Icc (-(N : ℤ)) N) a z‖ ^ 8)
    ((torus_integration.trig_sum_continuous _ a).norm.pow 8)]
  simp only [fourier_sum_cubic, torus_integration.fourier_character_formula]

end bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds
