import Proofs.abc_inequality_log
import Proofs.galois_surjectivity_bound
import Proofs.weierstrass_isogeny_lattice
import Proofs.weierstrass_isogeny_conjecture

namespace bounded_height_framework.prime_sum_bounded_measurable.effective_torsion_bounds

open diophantine_approximation_height_bounds valuation_height_bounds_4 NumberField Module Real

def explicit_bound (d D : ℕ) : ℕ := (2 ^ 2 ^ (17500 * 2 ^ d) * D) ^ (1920 * d)

theorem bound_inequality_effective_torsion_bounds {d : ℕ} {A D : ℝ} (hD : 1 ≤ D) (hA : 10 ^ 54 * d ^ 6 * 2 ^ d ≤ A) (hA1 : 1 ≤ A) :
    cm_effective_bound d D (7 / 6) (A * (1 + log D)) ≤ (A * D) ^ (1920 * d) := by
  have nonvanishing_log_representation : log D ≤ D - 1 := log_le_sub_one_of_pos (by linarith)
  have h_log_nonneg_14 : 0 ≤ log D := log_nonneg hD
  have h1 : (1 + A * (1 + log D)) / (1 - 5 * (7 / 6) / 6) ≤ 72 * (A * D) := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left nonvanishing_log_representation (by linarith : 0 ≤ A), mul_le_mul hA1 hD zero_le_one (by linarith)]
  have h0 : 0 ≤ (1 + A * (1 + log D)) / (1 - 5 * (7 / 6) / 6) := div_nonneg (by positivity) (by norm_num)
  have hX : (0 : ℝ) ≤ d ^ 6 * 2 ^ d := by positivity
  have h2 : 10 ^ 50 * (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + A * (1 + log D)) / (1 - 5 * (7 / 6) / 6)) ^ 2 ≤
      (A * D) ^ 3 :=
    calc _ ≤ 10 ^ 50 * (d : ℝ) ^ 6 * 2 ^ d * D * (72 * (A * D)) ^ 2 := by gcongr
      _ = 72 ^ 2 * 10 ^ 50 * ((d : ℝ) ^ 6 * 2 ^ d) * (D * (A * D) ^ 2) := by ring
      _ ≤ A * (D * (A * D) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
      _ = (A * D) ^ 3 := by ring
  have h3 : (A * D) ^ (1920 * d) = ((A * D) ^ 3) ^ (640 * d) := by
    rw [← pow_mul, show 3 * (640 * d) = 1920 * d by omega]
  exact (pow_le_pow_left₀ (by positivity) h2 _).trans h3.ge

theorem lift_exp_bound {d E : ℕ} (hE : 180 + 7 * d ≤ E) : 10 ^ 54 * d ^ 6 * 2 ^ d ≤ 2 ^ 2 ^ E :=
  calc 10 ^ 54 * d ^ 6 * 2 ^ d ≤ 2 ^ 180 * (2 ^ d) ^ 6 * 2 ^ d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 6))
    _ = 2 ^ (180 + 7 * d) := by ring
    _ ≤ 2 ^ 2 ^ E := Nat.pow_le_pow_right two_pos (hE.trans Nat.lt_two_pow_self.le)

theorem tower_bound_nat_instance (d : ℕ) : cone_small_valuation d (1 / 6) (2 ^ 2 ^ (17500 * 2 ^ d) : ℕ) := by
  have h : cone_small_valuation d (1 / (((5 : ℕ) : ℝ) + 1)) (2 ^ 2 ^ (2500 * 2 ^ d * (5 + 2)) : ℕ) :=
    bounded_height_framework.opaque_divisibility_property_holds d 5
  rwa [show 2500 * 2 ^ d * (5 + 2) = 17500 * 2 ^ d by ring,
    show (((5 : ℕ) : ℝ) + 1) = 6 by norm_num] at h

variable (F : Type) [Field F] [NumberField F]

theorem main_existence_bound_effective_torsion_bounds : ∃ c : ℝ, 0 ≤ c ∧ height_bound_condition_valuation_height_bounds_5 F (7 / 6) c ∧
    cm_effective_bound (finrank ℚ F) |(discr F : ℝ)| (7 / 6) c ≤ explicit_bound (finrank ℚ F) (discr F).natAbs := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hd : finrank ℚ F < 2 ^ finrank ℚ F := Nat.lt_two_pow_self
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 2 ^ 2 ^ (17500 * 2 ^ finrank ℚ F) := ⟨_, rfl⟩
  refine ⟨A * (1 + log |(discr F : ℝ)|), ?_, fun x h0 h1 => ?_, ?_⟩
  · have := log_nonneg hD
    positivity
  · have h := tower_bound_nat_instance (finrank ℚ F) F rfl x h0 h1
    rwa [← hA, show (1 + 1 / 6 : ℝ) = 7 / 6 by norm_num] at h
  · refine (bound_inequality_effective_torsion_bounds hD ?_ ?_).trans_eq ?_
    · rw [hA]
      exact_mod_cast lift_exp_bound (by omega)
    · rw [hA]
      exact_mod_cast Nat.one_le_two_pow
    · rw [explicit_bound, ← hA, Nat.cast_pow, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]

theorem main_implication_effective_torsion_bounds (h : cm_isogeny_class_condition) : weierstrass_curve_isomorphism_conjecture := fun F _ _ W₁ W₂ p h₁ h₂ hp hB hC =>
  have ⟨c, hc, habc, hle⟩ := main_existence_bound_effective_torsion_bounds F
  h F _ c (by norm_num) (by norm_num) hc habc W₁ W₂ p h₁ h₂ hp (hle.trans_lt (Nat.cast_lt.2 hB)) hC

theorem bound_at_least_twenty {d D : ℕ} (hd : 1 ≤ d) (hD : 1 ≤ D) : 20 ≤ explicit_bound d D := by
  have h1 : 5 ≤ 17500 * 2 ^ d := le_trans (by norm_num) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos d))
  have h2 : 2 ^ 5 ≤ 2 ^ 2 ^ (17500 * 2 ^ d) :=
    Nat.pow_le_pow_right two_pos (h1.trans Nat.lt_two_pow_self.le)
  exact ((le_trans (by norm_num) h2).trans (Nat.le_mul_of_pos_right _ hD)).trans
    (Nat.le_self_pow (by omega) _)

theorem main_result_with_bound (h : cm_prime_isogeny_condition) (hF : large_prime_surjectivity_implies_full) :
    effective_bound_property explicit_bound := fun F _ _ W p hΔ h_span_insert hp hB hD =>
  have ⟨c, hc, habc, hle⟩ := main_existence_bound_effective_torsion_bounds F
  have σ : F →+* ℂ := Classical.arbitrary _
  hF F W p hΔ hp ((bound_at_least_twenty finrank_pos
      (Int.natAbs_pos.2 (discr_ne_zero F))).trans hB.le) hD
    (h F _ c (by norm_num) (by norm_num) hc habc W σ p hΔ (h_span_insert σ) hp (hle.trans_lt (Nat.cast_lt.2 hB)))

end bounded_height_framework.prime_sum_bounded_measurable.effective_torsion_bounds
