import Proofs.equiv_polynomial_axioms
import Proofs.minkowski_lattice_bounds
set_option autoImplicit false

namespace ideal_saturation_main_theorems.E
open NumberField Module derivation_frame_existence derivation_frame_existence.primcodable_structure minkowski_lattice_bounds_2

theorem exists_bounded_monic_defining_polynomial.le_of_le_default {r : ℕ} {d : ℝ} (r1 : 1 ≤ r) (d1 : 1 ≤ d) : (4 * d) ^ r ≤ mollified_bound 2 r d ∧ 4 * d ≤ mollified_bound 2 r d ∧ r * (4 * 2 ^ r * d) ^ r ≤ mollified_bound 2 r d := by
  have C0prime_lower_bound : 2 ≤ 2 * d := by linarith
  have x1 := one_le_two.trans C0prime_lower_bound
  have a : 4 * d ≤ (2 * d) ^ 2 := by nlinarith
  have b : 2 ^ r ≤ (2 * d) ^ r := pow_le_pow_left₀ zero_le_two C0prime_lower_bound r
  have c : (r : ℝ) ≤ 2 ^ r := by exact_mod_cast Nat.lt_two_pow_self.le
  have e : 4 * 2 ^ r * d ≤ (2 * d) ^ (2 + r) := by
    rw [pow_add, mul_right_comm]
    exact mul_le_mul a b (by positivity) (by positivity)
  refine ⟨(pow_le_pow_left₀ (by positivity) a r).trans ?_, a.trans (pow_le_pow_right₀ x1 (by nlinarith)),
    (mul_le_mul (c.trans b) (pow_le_pow_left₀ (by positivity) e r) (by positivity) (by positivity)).trans ?_⟩
  · rw [← pow_mul]
    exact pow_le_pow_right₀ x1 (by nlinarith)
  · rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ x1 (by nlinarith)

theorem opaque_implication_chain_result_main_implication_chain_5 : auxiliary_data_spectral_sl2_analytic → environment_bundle → ideal_divisor_existence := by
  refine fun _ _ => ⟨2, fun K _ _ D norm_quotient_bound => ?_⟩
  obtain ⟨h1, h2, h3⟩ := exists_bounded_monic_defining_polynomial.le_of_le_default (finrank_pos (R := ℚ) (M := K)) (discr_abs_ge_one K)
  refine ⟨fun I hI => ?_, fun y => ?_⟩
  · obtain ⟨x, t, a, b, e, f, g⟩ := small K I norm_quotient_bound hI
    exact ⟨x, t, a, b, e.trans h1, ⟨x.isIntegral_coe, fun ι => (f ι).trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg D)))⟩, g⟩
  · obtain ⟨z, h⟩ := project_x K norm_quotient_bound y
    exact ⟨z, RingOfIntegers.isIntegral_coe _, fun ι => (h ι).trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg D))⟩

end ideal_saturation_main_theorems.E
