module
public import Mathlib

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence

theorem aeval_zero_implies_constant {σ F : Type} [Field F] (P : Polynomial F) (f : MvPowerSeries σ F)
    (hP : Polynomial.aeval f P = 0) (hd : P.derivative.eval (MvPowerSeries.constantCoeff f) ≠ 0) :
    f = algebraMap F (MvPowerSeries σ F) (MvPowerSeries.constantCoeff f) := by
  set c := MvPowerSeries.constantCoeff f with hc
  set a : MvPowerSeries σ F := algebraMap F (MvPowerSeries σ F) c with ha
  have hconst (x : F) : MvPowerSeries.constantCoeff (algebraMap F (MvPowerSeries σ F) x) = x :=
    MvPowerSeries.constantCoeff_C x
  have heval (q : Polynomial F) : (q.map (algebraMap F (MvPowerSeries σ F))).eval a =
      algebraMap F (MvPowerSeries σ F) (q.eval c) := by
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, ha,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  obtain ⟨k, hk⟩ := (P.map (algebraMap F (MvPowerSeries σ F))).binomExpansion a (f - a)
  rw [add_sub_cancel, Polynomial.eval_map, ← Polynomial.aeval_def, hP, Polynomial.derivative_map,
    heval, heval] at hk
  have bilinear_form_add_left_pointwise_product_bilinear_shift : MvPowerSeries.constantCoeff (f - a) = 0 := by rw [map_sub, hconst, hc, sub_self]
  have hPc : P.eval c = 0 := by
    simpa [bilinear_form_add_left_pointwise_product_bilinear_shift, hconst] using (congrArg MvPowerSeries.constantCoeff hk).symm
  set Q : MvPowerSeries σ F :=
    algebraMap F (MvPowerSeries σ F) (P.derivative.eval c) + k * (f - a) with hQ
  have h_is_unit_14 : IsUnit Q := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hQ, map_add, map_mul, bilinear_form_add_left_pointwise_product_bilinear_shift, mul_zero, add_zero,
      hconst]
    exact hd.isUnit
  have hmul : (f - a) * Q = 0 := by
    rw [hPc, map_zero, zero_add] at hk
    rw [hQ]
    linear_combination -hk
  exact sub_eq_zero.mp (h_is_unit_14.mul_left_eq_zero.mp hmul)

end valuation_height_bounds_3.derivations_and_power_series_independence
