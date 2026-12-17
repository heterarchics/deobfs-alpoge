module

public import Proofs.witt_kahler_derivation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
namespace taylor_series_derivation

open Polynomial

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [CharZero L] [Algebra k L]

def artin_exponential_series (D : Derivation k K K) (x : K →ₐ[k] L) (f : K) : PowerSeries L :=
  PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • x (D^[n] f)

variable (D : Derivation k K K) (x : K →ₐ[k] L)

theorem taylor_coeff_formula_valuation_height_bounds_5 (f : K) (n : ℕ) :
    PowerSeries.coeff n (artin_exponential_series D x f) = ((n.factorial : ℚ)⁻¹) • x (D^[n] f) := by
  simp [artin_exponential_series]

theorem taylor_series_derivative (f : K) :
    PowerSeries.derivative (R := L) (artin_exponential_series D x f) = artin_exponential_series D x (D f) := by
  ext n
  rw [PowerSeries.coeff_derivative, taylor_coeff_formula_valuation_height_bounds_5, taylor_coeff_formula_valuation_height_bounds_5, Function.iterate_succ_apply]
  have h : ((n + 1).factorial : L) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  simp only [Rat.smul_def, Nat.factorial_succ, Nat.cast_mul, Rat.cast_inv, Rat.cast_mul, Rat.cast_natCast]
  push_cast
  field_simp

theorem taylor_series_add (f g : K) : artin_exponential_series D x (f + g) = artin_exponential_series D x f + artin_exponential_series D x g := by
  ext n
  simp [taylor_coeff_formula_valuation_height_bounds_5, iterate_map_add, smul_add]

theorem taylor_series_mul_valuation_height_bounds_5 (f g : K) : artin_exponential_series D x (f * g) = artin_exponential_series D x f * artin_exponential_series D x g := by
  ext n
  induction n generalizing f g with
  | zero => rw [PowerSeries.coeff_mul]; simp [taylor_coeff_formula_valuation_height_bounds_5]
  | succ n ih =>
    have hn : ((n : L) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    refine mul_right_cancel₀ hn ?_
    rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative, taylor_series_derivative,
      Derivation.leibniz D f g, smul_eq_mul, smul_eq_mul, taylor_series_add, map_add, ih, ih,
      (PowerSeries.derivative (R := L)).leibniz, taylor_series_derivative, taylor_series_derivative, smul_eq_mul,
      smul_eq_mul, map_add]

theorem taylor_series_of_constant (c : k) :
    artin_exponential_series D x (algebraMap k K c) = PowerSeries.C (algebraMap k L c) := by
  ext n
  rcases n with _ | n
  · simp [taylor_coeff_formula_valuation_height_bounds_5]
  · rw [taylor_coeff_formula_valuation_height_bounds_5, Function.iterate_succ_apply, Derivation.map_algebraMap, iterate_map_zero, map_zero,
      smul_zero, PowerSeries.coeff_C]
    simp

def taylor_ring_hom : K →ₐ[k] PowerSeries L where
  toFun := artin_exponential_series D x
  map_one' := by simpa using taylor_series_of_constant D x 1
  map_mul' := taylor_series_mul_valuation_height_bounds_5 D x
  map_zero' := by simpa using taylor_series_of_constant D x 0
  map_add' := taylor_series_add D x
  commutes' c := by
    rw [taylor_series_of_constant]
    simp only [MvPowerSeries.algebraMap_apply]
    rfl

theorem alg_hom_power_series_eval_apply (f : K) : taylor_ring_hom D x f = artin_exponential_series D x f := rfl

theorem alg_hom_power_series_eval_of_unit_deriv {t : K} (ht : D t = 1) :
    taylor_ring_hom D x t = PowerSeries.C (x t) + PowerSeries.X := by
  ext n
  rw [alg_hom_power_series_eval_apply, taylor_coeff_formula_valuation_height_bounds_5, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
  rcases n with _ | _ | n
  · simp
  · simp [ht]
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ht, Derivation.map_one_eq_zero, iterate_map_zero]
    simp

end taylor_series_derivation
end valuation_height_bounds_4.heights_valuations_kahler
