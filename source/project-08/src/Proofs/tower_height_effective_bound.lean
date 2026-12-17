import Proofs.supersingular_reduction

namespace bounded_height_framework.prime_sum_bounded_measurable.weierstrass_torsion_effective_bounds

open valuation_height_bounds_4

def tower_height_bound_weierstrass_torsion_effective_bounds (d D : ℕ) : ℕ := 2 ^ 2 ^ (252500 * 2 ^ d + 8) * (2 + Nat.log 2 D) ^ 120

theorem arithmetic_inequality_for_bound {T K c d A L : ℕ} (hT : T ≤ A) (hK : K ≤ A) (hc : c ≤ A) (hd : 120 * d + 1 ≤ A)
    (hA : 202 ≤ A) (hL : 1 ≤ L) :
    T + 120 * d + 1 + K + c * (2 * (d + 100 * A * L)) ^ 120 ≤ A ^ 256 * L ^ 120 := by
  have a_jl_decomposition : A ≤ A * L := Nat.le_mul_of_pos_right _ hL
  have h1 : 2 * (d + 100 * A * L) ≤ A ^ 2 * L := by
    have : 202 * (A * L) ≤ A * (A * L) := Nat.mul_le_mul_right _ hA
    calc 2 * (d + 100 * A * L) = 2 * d + 200 * (A * L) := by ring
      _ ≤ A * (A * L) := by omega
      _ = A ^ 2 * L := by ring
  have h2 : c * (2 * (d + 100 * A * L)) ^ 120 ≤ A ^ 241 * L ^ 120 :=
    calc _ ≤ A * (A ^ 2 * L) ^ 120 := Nat.mul_le_mul hc (Nat.pow_le_pow_left h1 _)
      _ = A ^ 241 * L ^ 120 := by ring
  have h3 : A ≤ A ^ 241 * L ^ 120 :=
    (Nat.le_self_pow (by norm_num) A).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL))
  have h4 : 4 * (A ^ 241 * L ^ 120) ≤ A ^ 15 * (A ^ 241 * L ^ 120) :=
    Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_self_pow (by norm_num) A))
  calc _ ≤ 4 * (A ^ 241 * L ^ 120) := by omega
    _ ≤ A ^ 15 * (A ^ 241 * L ^ 120) := h4
    _ = A ^ 256 * L ^ 120 := by ring

def tower_double_exp_valuation_height_bounds_5 (k : ℕ) : ℕ := 2 ^ 2 ^ k

theorem tower_degree_monotone {m n : ℕ} (h : m ≤ n) : tower_double_exp_valuation_height_bounds_5 m ≤ tower_double_exp_valuation_height_bounds_5 n :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem tower_exponent_bound_equals_iterated_power : tower_exponent_bound_valuation_height_bounds_5_2 = tower_double_exp_valuation_height_bounds_5 2170 := rfl

theorem bound_estimate_with_log {c d D E : ℕ} (hK : (c * 2 ^ 120 * (42 * 120) ^ (21 * 120)) ^ 2 ≤ tower_double_exp_valuation_height_bounds_5 17)
    (hc : c ≤ tower_double_exp_valuation_height_bounds_5 17) (hE : 2170 ≤ E) (hd : 120 * d + 1 ≤ E) :
    explicit_bound_formula_valuation_height_bounds_5_2 c 120 d (tower_double_exp_valuation_height_bounds_5 E) D ≤ tower_double_exp_valuation_height_bounds_5 (E + 8) * (2 + Nat.log 2 D) ^ 120 := by
  have apply_bound_lemma := tower_degree_monotone (show 17 ≤ E by omega)
  have h_idempotent : E ≤ tower_double_exp_valuation_height_bounds_5 E := (Nat.lt_two_pow_self (n := E)).le.trans Nat.lt_two_pow_self.le
  have z_sub_x_ne_zero : tower_double_exp_valuation_height_bounds_5 (E + 8) = tower_double_exp_valuation_height_bounds_5 E ^ 256 := by
    unfold tower_double_exp_valuation_height_bounds_5
    rw [pow_add 2 E 8, pow_mul]
    norm_num
  rw [z_sub_x_ne_zero]
  exact arithmetic_inequality_for_bound (tower_exponent_bound_equals_iterated_power.le.trans (tower_degree_monotone hE)) (hK.trans apply_bound_lemma) (hc.trans apply_bound_lemma)
    (hd.trans h_idempotent) (le_trans (le_trans (by norm_num) hE) h_idempotent) (le_trans one_le_two (Nat.le_add_right _ _))

theorem bound_le_tower_height_bound (d D : ℕ) : bound d D ≤ tower_height_bound_weierstrass_torsion_effective_bounds d D := by
  have hd : d < 2 ^ d := Nat.lt_two_pow_self
  have hA : tower_double_exp_weierstrass_torsion_effective_bounds d 99 = tower_double_exp_valuation_height_bounds_5 (252500 * 2 ^ d) :=
    congrArg tower_double_exp_valuation_height_bounds_5 (by ring : 2500 * 2 ^ d * (99 + 2) = 252500 * 2 ^ d)
  unfold bound
  rw [hA]
  exact bound_estimate_with_log (by decide +kernel) (by decide +kernel) (by omega) (by omega)

theorem tower_height_bound_satisfies_effective_property : effective_bound_property tower_height_bound_weierstrass_torsion_effective_bounds := fun F _ _ W p hΔ h_span_insert hp hB hD =>
  effective_bound_property_proof F W p hΔ h_span_insert hp ((bound_le_tower_height_bound _ _).trans_lt hB) hD

end bounded_height_framework.prime_sum_bounded_measurable.weierstrass_torsion_effective_bounds
