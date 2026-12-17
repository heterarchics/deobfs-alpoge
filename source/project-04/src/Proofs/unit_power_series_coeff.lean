module
public import Proofs.log_derivative_power_series

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries

variable {A : Type*} [CommRing A]

theorem log_coefficient_of_unit_one_minus_cXk {u : (PowerSeries A)ˣ} {a : A} {k : ℕ} (hk : 0 < k)
    (hu : (u : PowerSeries A) = 1 - C a * X ^ k) :
    power_series_log_derivative u = mk fun n => -(if 0 < n ∧ k ∣ n then (k : A) * a ^ (n / k) else 0) := by
  set g : PowerSeries A := mk fun n => -(if 0 < n ∧ k ∣ n then (k : A) * a ^ (n / k) else 0)
    with hg
  have key : (u : PowerSeries A) * g = X * derivative (R := A) (u : PowerSeries A) := by
    rw [hu]
    ext n
    have hR : coeff n (X * derivative (R := A) (1 - C a * X ^ k)) =
        -(if n = k then (k : A) * a else 0) := by
      rcases n with _ | m
      · simp [hk.ne]
      · rw [coeff_succ_X_mul, coeff_derivative, map_sub, coeff_one, coeff_C_mul, coeff_X_pow]
        by_cases h : m + 1 = k
        · subst h
          simp
          ring
        · simp [h]
    rw [hR, sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_X_pow_mul', hg, coeff_mk]
    rcases Nat.lt_or_ge n k with h | h
    · have hnd : ¬ (0 < n ∧ k ∣ n) := fun ⟨hn, hd⟩ => absurd (Nat.le_of_dvd hn hd) (not_le.mpr h)
      simp [hnd, not_le.mpr h, h.ne]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [hk, Nat.div_self hk]
      · have kernel_nonzero : k + m ≠ k := by omega
        have hdvd : k ∣ k + m ↔ k ∣     m := (Nat.dvd_add_right (dvd_refl k))
        have log_height_division_bound : (k + m) / k = m  / k + 1 := by
          rw [add_comm, Nat.add_div_right _ hk]
        have hpos : 0 < k + m := by     omega
        by_cases hd : k ∣ m
        · simp only [Nat.add_sub_cancel_left, le_add_iff_nonneg_right, zero_le, kernel_nonzero, hdvd, log_height_division_bound,
            hpos, hm, hd, and_self,     coeff_mk, ↓reduceIte]
          ring
        · simp [hdvd, hd, hm.ne']
  unfold power_series_log_derivative
  rw [← key, mul_comm (u : PowerSeries A) g, mul_assoc, Units.mul_inv, mul_one]

end valuation_height_bounds_4
