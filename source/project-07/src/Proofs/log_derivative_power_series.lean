module
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries

variable {A : Type*} [CommRing A]

noncomputable def power_series_log_derivative (u : (PowerSeries A)ˣ) : PowerSeries A :=
  X * derivative (R := A) (u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)

theorem log_derivative_factorization (u : (PowerSeries A)ˣ) :
    X * derivative (R := A) (u : PowerSeries A) = (u : PowerSeries A) * power_series_log_derivative u := by
  have h := u.mul_inv
  rw [power_series_log_derivative]
  rw [mul_comm (u : PowerSeries A), mul_assoc, u.inv_mul, mul_one]

theorem log_derivative_additive (u v : (PowerSeries A)ˣ) : power_series_log_derivative (u * v) = power_series_log_derivative u + power_series_log_derivative v := by
  have hu := u.mul_inv
  have boolean_component_weight := v.mul_inv
  simp only [power_series_log_derivative, mul_inv_rev, Units.val_mul, Derivation.leibniz, smul_eq_mul]
  calc
    _ = X * derivative (R := A) (v : PowerSeries A) * ((v⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
          ((u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)) +
        X * derivative (R := A) (u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
          ((v : PowerSeries A) * ((v⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)) := by ring
    _ = _ := by rw [hu, boolean_component_weight, mul_one, mul_one, add_comm]

private theorem log_derivative_one_zero : power_series_log_derivative (1 : (PowerSeries A)ˣ) = 0 := by
  simp [power_series_log_derivative]

private noncomputable def log_derivative_monoid_hom : (PowerSeries A)ˣ →* Multiplicative (PowerSeries A) where
  toFun u := Multiplicative.ofAdd (power_series_log_derivative u)
  map_one' := by rw [log_derivative_one_zero, ofAdd_zero]
  map_mul' u v := by rw [log_derivative_additive, ofAdd_add]

theorem log_derivative_integer_power (u : (PowerSeries A)ˣ) (e : ℤ) :
    power_series_log_derivative (u ^ e) = C (e : A) * power_series_log_derivative u := by
  have h := map_zpow (log_derivative_monoid_hom (A := A)) u e
  change Multiplicative.ofAdd (power_series_log_derivative (u ^ e)) = Multiplicative.ofAdd (power_series_log_derivative u) ^ e at h
  rw [← ofAdd_zsmul] at h
  rw [Multiplicative.ofAdd.injective h, zsmul_eq_mul, map_intCast]

theorem log_derivative_finite_product {ι : Type*} (s : Finset ι) (u : ι → (PowerSeries A)ˣ) (e : ι → ℤ) :
    power_series_log_derivative (∏ i ∈ s, u i ^ e i) = ∑ i ∈ s, C (e i : A) * power_series_log_derivative (u i) := by
  have h := map_prod (log_derivative_monoid_hom (A := A)) (fun i => u i ^ e i) s
  change Multiplicative.ofAdd (power_series_log_derivative (∏ i ∈ s, u i ^ e i)) =
    ∏ i ∈ s, Multiplicative.ofAdd (power_series_log_derivative (u i ^ e i)) at h
  rw [← ofAdd_sum] at h
  rw [Multiplicative.ofAdd.injective h]
  exact Finset.sum_congr rfl fun i _ => log_derivative_integer_power (u i) (e i)

end valuation_height_bounds_4
