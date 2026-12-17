module

public import Proofs.cubic_fourier_moments
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds
open UnitAddTorus MeasureTheory

namespace negation_symmetry_torus

theorem fourier_neg_symmetry {d : Type*} [Fintype d] (m : d → ℤ) (t : UnitAddTorus d) :
    mFourier (-m) t = mFourier m (-t) := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_apply, neg_smul, smul_neg]

theorem volume_is_probability_measure {d : Type*} [Fintype d] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) :=
  ⟨by simp [volume_pi, Measure.pi_univ, AddCircle.measure_univ]⟩

theorem volume_neg_invariant {d : Type*} [Fintype d] :
    (volume : Measure (UnitAddTorus d)).neg = volume :=
  have := volume_is_probability_measure (d := d)
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)).neg :=
    ⟨by rw [Measure.neg_apply, Set.neg_univ, measure_univ]⟩
  have : (volume : Measure (UnitAddTorus d)).neg.IsAddHaarMeasure :=
    (AddEquiv.neg (UnitAddTorus d)).isAddHaarMeasure_map volume continuous_neg continuous_neg
  Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem dirichlet_kernel_negation_symmetry (I : Finset ℤ) (a : ℤ → ℂ) (t : UnitAddTorus (Fin 2)) :
    fourier_sum_cubic (I.image fun n => -n) a t = fourier_sum_cubic I (fun n => a (-n)) (-t) := by
  unfold fourier_sum_cubic
  rw [Finset.sum_image fun x _ y _ h => neg_injective h]
  refine Finset.sum_congr rfl fun n _ => ?_
  have boolean_component_weight : (![-n, (-n) ^ 3] : Fin 2 → ℤ) = -![n, n ^ 3] := by
    ext i
    fin_cases i <;> simp [Odd.neg_pow (by decide : Odd 3)]
  rw [boolean_component_weight, fourier_neg_symmetry]

end negation_symmetry_torus

open negation_symmetry_torus in
theorem negation_symmetry_integral_eighth_power_trivial : negation_symmetry_torus := by
  intro I a
  have : (volume : Measure (UnitAddTorus (Fin 2))).IsNegInvariant := ⟨volume_neg_invariant⟩
  simp_rw [dirichlet_kernel_negation_symmetry]
  exact integral_neg_eq_self (fun t => ‖fourier_sum_cubic I (fun n => a (-n)) t‖ ^ 8) volume

end bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds
