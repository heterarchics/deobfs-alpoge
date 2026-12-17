import Proofs.laurent_pole_approximation

noncomputable section

open Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3.derivative_map_closure

private theorem hahn_derivative_coeff_formula_derivative_map_closure (f : ℂ⸨X⸩) (n : ℤ) : (shift_deriv f).coeff n = ((n + 1 : ℤ) : ℂ) * f.coeff (n + 1) := by
  simp [shift_deriv, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, zsmul_eq_mul]

private theorem hahn_derivative_of_power_series (F : PowerSeries ℂ) :
    shift_deriv (HahnSeries.ofPowerSeries ℤ ℂ F) =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (R := ℂ) F) := by
  ext n
  rw [hahn_derivative_coeff_formula_derivative_map_closure, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases lt_or_ge n 0 with h | h
  · simp only [h, ↓reduceIte]
    by_cases h1 : n + 1 < 0
    · simp only [h1, ↓reduceIte, mul_zero]
    · have : n + 1 = 0 := by omega
      rw [this]; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      PowerSeries.coeff_derivative]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have : ((m : ℤ) + 1).natAbs = m + 1 := by omega
    rw [this, Int.natAbs_natCast, mul_comm]
    push_cast; ring

private theorem derivative_single_mul (m : ℤ) (h : ℂ⸨X⸩) :
    shift_deriv (HahnSeries.single m 1 * h) =
      algebraMap ℂ ℂ⸨X⸩ (m : ℂ) * (HahnSeries.single (m - 1) 1 * h) +
        HahnSeries.single m 1 * shift_deriv h := by
  ext n
  simp only [HahnSeries.coeff_add, hahn_derivative_coeff_formula_derivative_map_closure, HahnSeries.coeff_single_mul,
    LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    one_mul]
  rw [show n + 1 - m = n - (m - 1) by ring, show n - m + 1 = n - (m - 1) by ring]
  push_cast; ring

private theorem single_succ_eq_mul_single_one (m n : ℤ) :
    (HahnSeries.single (m + n) (1 : ℂ) : ℂ⸨X⸩) = HahnSeries.single m 1 * HahnSeries.single n 1 := by
  rw [HahnSeries.single_mul_single, one_mul]

theorem antiderivative_mul (f g : ℂ⸨X⸩) : shift_deriv (f * g) = shift_deriv f * g + f * shift_deriv g := by
  obtain ⟨a, P, rfl⟩ : ∃ a P, f = HahnSeries.single a 1 * HahnSeries.ofPowerSeries ℤ ℂ P :=
    ⟨_, _, (LaurentSeries.single_order_mul_powerSeriesPart f).symm⟩
  obtain ⟨b, Q, rfl⟩ : ∃ b Q, g = HahnSeries.single b 1 * HahnSeries.ofPowerSeries ℤ ℂ Q :=
    ⟨_, _, (LaurentSeries.single_order_mul_powerSeriesPart g).symm⟩
  have hPQ : shift_deriv (HahnSeries.ofPowerSeries ℤ ℂ P * HahnSeries.ofPowerSeries ℤ ℂ Q) =
      shift_deriv (HahnSeries.ofPowerSeries ℤ ℂ P) * HahnSeries.ofPowerSeries ℤ ℂ Q +
        HahnSeries.ofPowerSeries ℤ ℂ P * shift_deriv (HahnSeries.ofPowerSeries ℤ ℂ Q) := by
    rw [← map_mul, hahn_derivative_of_power_series, hahn_derivative_of_power_series, hahn_derivative_of_power_series, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring
  have e : HahnSeries.single a (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ P *
      (HahnSeries.single b 1 * HahnSeries.ofPowerSeries ℤ ℂ Q) =
      HahnSeries.single (a + b) 1 *
        (HahnSeries.ofPowerSeries ℤ ℂ P * HahnSeries.ofPowerSeries ℤ ℂ Q) := by
    rw [single_succ_eq_mul_single_one]; ring
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by ring⟩
  rw [e, derivative_single_mul, derivative_single_mul, derivative_single_mul, hPQ]
  have h1 : (HahnSeries.single (a + 1 + (b + 1)) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single a 1 * HahnSeries.single b 1 * HahnSeries.single 1 1 *
        HahnSeries.single 1 1 := by
    simp only [← single_succ_eq_mul_single_one]; ring_nf
  have h2 : (HahnSeries.single (a + 1 + (b + 1) - 1) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single a 1 * HahnSeries.single b 1 * HahnSeries.single 1 1 := by
    simp only [← single_succ_eq_mul_single_one]; ring_nf
  have h3 : (HahnSeries.single (a + 1) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single a 1 * HahnSeries.single 1 1 :=
    single_succ_eq_mul_single_one a 1
  have h4 : (HahnSeries.single (b + 1) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single b 1 * HahnSeries.single 1 1 :=
    single_succ_eq_mul_single_one b 1
  rw [h1, h2, add_sub_cancel_right, add_sub_cancel_right, h3, h4]
  simp only [Int.cast_add, Int.cast_one, map_add, map_one]
  ring_nf

private theorem hahn_derivative_const_zero (c : ℂ) : shift_deriv (algebraMap ℂ ℂ⸨X⸩ c) = 0 := by
  ext n
  rw [hahn_derivative_coeff_formula_derivative_map_closure, LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single,
    HahnSeries.coeff_zero]
  split_ifs with h
  · rw [h]; simp
  · simp

def hahn_derivative_as_derivation : Derivation ℂ ℂ⸨X⸩ ℂ⸨X⸩ where
  toFun := shift_deriv
  map_add' f g := map_add _ f g
  map_smul' c f := by
    rw [RingHom.id_apply, Algebra.smul_def, antiderivative_mul, hahn_derivative_const_zero, zero_mul, zero_add,
      LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
  map_one_eq_zero' := by
    ext n
    change (shift_deriv 1).coeff n = (0 : ℂ⸨X⸩).coeff n
    rw [← map_one (algebraMap ℂ ℂ⸨X⸩), hahn_derivative_const_zero]
  leibniz' f g := by
    change shift_deriv (f * g) = f • shift_deriv g + g • shift_deriv f
    rw [antiderivative_mul, smul_eq_mul, smul_eq_mul]; ring

theorem derivation_eq_derivative_map (f : ℂ⸨X⸩) : hahn_derivative_as_derivation f = shift_deriv f := rfl

theorem derivative_aeval_polynomial (P : ℂ[X]) (y : ℂ⸨X⸩) : shift_deriv (aeval y P) = aeval y (derivative P) * shift_deriv y := by
  rw [← derivation_eq_derivative_map, Derivation.map_aeval, smul_eq_mul, derivation_eq_derivative_map]

theorem derivative_nonzero_nonzero_order {f : ℂ⸨X⸩} (hf : f ≠ 0) (ho : f.order ≠ 0) : shift_deriv f ≠ 0 := by
  intro h
  have := congrArg (fun g : ℂ⸨X⸩ => g.coeff (f.order - 1)) h
  simp only [hahn_derivative_coeff_formula_derivative_map_closure, sub_add_cancel, HahnSeries.coeff_zero] at this
  rcases mul_eq_zero.mp this with h1 | h1
  · exact ho (by exact_mod_cast h1)
  · exact hf (HahnSeries.coeff_order_eq_zero.mp h1)

theorem aeval_nonvanishing {φ : ℂ⸨X⸩} (hφ : φ.order < 0) {p : ℂ[X]} (hp : p ≠ 0) : aeval φ p ≠ 0 := by
  induction h : p.natDegree generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero h, aeval_C]
    intro h0
    apply hp
    rw [eq_C_of_natDegree_eq_zero h, C_eq_zero]
    exact (algebraMap ℂ ℂ⸨X⸩).injective (h0.trans (map_zero _).symm)
  | succ n ih =>
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hp, h]; exact_mod_cast Nat.succ_ne_zero n)
    have hq := mul_divByMonic_eq_iff_isRoot.mpr hr
    have zero_character_bounded_denominator : p /ₘ (X - C r) ≠ 0 := by
      intro zero_character_bounded_denominator; rw [zero_character_bounded_denominator, mul_zero] at hq; exact hp hq.symm
    have total_coeff_degree : (p /ₘ (X - C r)).natDegree = n := by
      have := natDegree_mul (X_sub_C_ne_zero r) zero_character_bounded_denominator
      rw [hq, h, natDegree_X_sub_C] at this; omega
    rw [← hq, map_mul]
    refine mul_ne_zero ?_ (ih zero_character_bounded_denominator total_coeff_degree)
    rw [map_sub, aeval_X, aeval_C, sub_ne_zero]
    intro he
    rw [he, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at hφ
    exact lt_irrefl _ hφ

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3.derivative_map_closure
