module
public import Proofs.formal_power_series_valuation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

variable {ι T F : Type} [Field F] {x : ι → F} {w : ι → MvPowerSeries T F}

theorem formally_rational_at_point.growth_bound_finset_sum {m : Type} (s : Finset m) {f : m → MvPowerSeries T F}
    (hf : ∀ i ∈ s, formally_rational_at_point x w (f i)) : formally_rational_at_point x w (∑ i ∈ s, f i) :=
  Subalgebra.sum_mem (convergent_power_series_subalgebra x w) hf

variable {m : Type} [Fintype m] [DecidableEq m] {M : Matrix m m (MvPowerSeries T F)}

private theorem matrix_lift_to_val_ring (hM : ∀ i j, formally_rational_at_point x w (M i j)) :
    ∃ N : Matrix m m (convergent_power_series_subalgebra x w),
      (convergent_power_series_subalgebra x w).val.toRingHom.mapMatrix N = M :=
  ⟨fun i j => ⟨M i j, hM i j⟩, rfl⟩

theorem formally_rational_at_point.det (hM : ∀ i j, formally_rational_at_point x w (M i j)) : formally_rational_at_point x w M.det := by
  obtain ⟨N, rfl⟩ := matrix_lift_to_val_ring hM
  rw [← RingHom.map_det]
  exact N.det.2

theorem unit_det_of_nonzero_constant_coeff (h : MvPowerSeries.constantCoeff M.det ≠ 0) :
    IsUnit M.det :=
  MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

theorem formally_rational_at_point.inverse_matrix_converges (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (hM : ∀ i j, formally_rational_at_point x w (M i j)) (h : MvPowerSeries.constantCoeff M.det ≠ 0) (i j : m) :
    formally_rational_at_point x w (M⁻¹ i j) := by
  have hinv : Ring.inverse M.det = M.det⁻¹ := by
    rw [← mul_one (Ring.inverse M.det), ← MvPowerSeries.mul_inv_cancel _ h, ← mul_assoc,
      Ring.inverse_mul_cancel _ (unit_det_of_nonzero_constant_coeff h), one_mul]
  have hadj : formally_rational_at_point x w (M.adjugate i j) := by
    obtain ⟨N, rfl⟩ := matrix_lift_to_val_ring hM
    rw [← RingHom.map_adjugate]
    exact (N.adjugate i j).2
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, hinv]
  exact ((formally_rational_at_point.det hM).one_inv_x hw0 h).mul hadj

end valuation_height_bounds_3.derivations_and_power_series_independence
