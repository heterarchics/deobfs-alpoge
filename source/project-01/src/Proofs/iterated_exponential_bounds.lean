import Mathlib
import Proofs.bounded_degree_approximation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness

theorem iterate_add_approximation_growth_bounds (a b x : ℕ) : iterated_power_tower_bounded_height_finiteness a (iterated_power_tower_bounded_height_finiteness b x) = iterated_power_tower_bounded_height_finiteness (a + b) x := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [tower_succ_recurrence, ih, show a + 1 + b = (a + b) + 1 by omega, tower_succ_recurrence]

theorem iterated_op_monotone_succ (k x : ℕ) : iterated_power_tower_bounded_height_finiteness k x ≤ iterated_power_tower_bounded_height_finiteness (k + 1) x := by
  rw [tower_succ_recurrence]; exact Nat.lt_two_pow_self.le

theorem iterate_monotone_approximation_growth_bounds {a b : ℕ} (h : a ≤ b) (x : ℕ) : iterated_power_tower_bounded_height_finiteness a x ≤ iterated_power_tower_bounded_height_finiteness b x :=
  monotone_nat_of_le_succ (f := fun k => iterated_power_tower_bounded_height_finiteness k x) (fun k => iterated_op_monotone_succ k x) h

theorem iterate_ge_self_approximation_growth_bounds (k x : ℕ) : x ≤ iterated_power_tower_bounded_height_finiteness k x := iterate_monotone_approximation_growth_bounds (Nat.zero_le k) x

theorem mono_right_2 (k : ℕ) {x y : ℕ} (h : x ≤ y) : iterated_power_tower_bounded_height_finiteness k x ≤ iterated_power_tower_bounded_height_finiteness k y := by
  induction k with
  | zero => exact h
  | succ k ih => rw [tower_succ_recurrence, tower_succ_recurrence]; exact Nat.pow_le_pow_right (by norm_num) ih

theorem growth_param_conditions.mono {M M' : ℕ} (h : growth_param_conditions M) (h' : M ≤ M') : growth_param_conditions M' := le_trans h h'

theorem growth_param_conditions.iterated_power_tower_bounded_height_finiteness {M : ℕ} (h : growth_param_conditions M) (k : ℕ) : growth_param_conditions (iterated_power_tower_bounded_height_finiteness k M) := h.mono (iterate_ge_self_approximation_growth_bounds k M)

theorem growth_param_conditions.linear_fraction_bounds {M : ℕ} (h : growth_param_conditions M) : (65536 : ℝ) ≤ M := by exact_mod_cast (show 65536 ≤ M from h)

theorem growth_param_conditions.two_pow_q_le_C {M : ℕ} (h : growth_param_conditions M) {c : ℕ} (hc : c ≤ 1000) : M ^ c ≤ 2 ^ M := by
  have h' : 65536 ≤ M := h
  obtain ⟨q, hq⟩ : ∃ q, q = M / 1000 := ⟨_, rfl⟩
  have q_ge_65 : 65 ≤ q := by omega
  have key : ∀ q, 65 ≤ q → 1000 * (q + 1) ≤ 2 ^ q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => norm_num
    | succ q hq ih => rw [pow_succ]; omega
  have h1 : M ≤ 2 ^ q := le_trans (by omega) (key q q_ge_65)
  calc M ^ c ≤ (2 ^ q) ^ c := Nat.pow_le_pow_left h1 c
    _ = 2 ^ (q * c) := by rw [← pow_mul]
    _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.div_mul_le_self M 1000])

theorem up {M k c a : ℕ} (h : growth_param_conditions M) (hc : c ≤ 1000) (ha : a ≤ iterated_power_tower_bounded_height_finiteness k M ^ c) : a ≤ iterated_power_tower_bounded_height_finiteness (k + 1) M :=
  le_trans ha (by rw [tower_succ_recurrence]; exact (h.iterated_power_tower_bounded_height_finiteness k).two_pow_q_le_C hc)

theorem tower_step_lemma {M k c a b : ℕ} (h : growth_param_conditions M) (hc : c ≤ 999) (ha : a ≤ iterated_power_tower_bounded_height_finiteness (k + 1) M)
    (hb : b ≤ iterated_power_tower_bounded_height_finiteness k M ^ c) : a ^ b ≤ iterated_power_tower_bounded_height_finiteness (k + 2) M := by
  rw [tower_succ_recurrence] at ha
  calc a ^ b ≤ (2 ^ iterated_power_tower_bounded_height_finiteness k M) ^ b := Nat.pow_le_pow_left ha b
    _ = 2 ^ (iterated_power_tower_bounded_height_finiteness k M * b) := by rw [← pow_mul]
    _ ≤ 2 ^ iterated_power_tower_bounded_height_finiteness (k + 1) M := Nat.pow_le_pow_right (by norm_num)
        (up h (c := c + 1) (by omega) (by rw [pow_succ']; exact Nat.mul_le_mul_left _ hb))
    _ = iterated_power_tower_bounded_height_finiteness (k + 2) M := (tower_succ_recurrence _ _).symm

theorem T_zero_left (M : ℕ) : T 0 M = M := rfl
theorem tower_iterated_exp_composition (a b M : ℕ) : T a (iterated_power_tower_bounded_height_finiteness b M) = T (a + b) M := by unfold T; rw [iterate_add_approximation_growth_bounds]
theorem tower_succ_eq_two_pow (k M : ℕ) : T (k + 1) M = 2 ^ iterated_power_tower_bounded_height_finiteness k M := by unfold T; rw [tower_succ_recurrence]; push_cast; rfl
theorem product_xy_le_T {M : ℕ} (h : growth_param_conditions M) (k : ℕ) : (65536 : ℝ) ≤ T k M := (h.iterated_power_tower_bounded_height_finiteness k).linear_fraction_bounds
theorem tower_monotone_in_level {a b : ℕ} (h : a ≤ b) (M : ℕ) : T a M ≤ T b M := by
  unfold T; exact_mod_cast iterate_monotone_approximation_growth_bounds h M
theorem shifted_iterate_monotone (k : ℕ) {x y : ℕ} (h : x ≤ y) : T k x ≤ T k y := by
  unfold T; exact_mod_cast mono_right_2 k h
theorem tower_pow_le_succ {M k c : ℕ} (h : growth_param_conditions M) (hc : c ≤ 1000) : T k M ^ c ≤ T (k + 1) M := by
  unfold T; exact_mod_cast up h hc le_rfl

theorem tower_exp_bound_bounded_height_finiteness {M k c : ℕ} {x : ℝ} (h : growth_param_conditions M) (hc : c ≤ 999) (hx : x ≤ T k M ^ c) :
    Real.exp x ≤ T (k + 2) M := by
  have h3 : (3 : ℕ) ≤ iterated_power_tower_bounded_height_finiteness (k + 1) M := le_trans (by norm_num) (show 65536 ≤ _ from h.iterated_power_tower_bounded_height_finiteness (k + 1))
  have h1 : 3 ^ (iterated_power_tower_bounded_height_finiteness k M ^ c) ≤ iterated_power_tower_bounded_height_finiteness (k + 2) M := tower_step_lemma h hc h3 le_rfl
  have h2 : Real.exp x ≤ Real.exp 1 ^ (iterated_power_tower_bounded_height_finiteness k M ^ c) := by
    rw [← Real.exp_nat_mul, mul_one]
    apply Real.exp_le_exp.2
    unfold T at hx
    exact_mod_cast hx
  have h4 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  calc Real.exp x ≤ Real.exp 1 ^ (iterated_power_tower_bounded_height_finiteness k M ^ c) := h2
    _ ≤ 3 ^ (iterated_power_tower_bounded_height_finiteness k M ^ c) := pow_le_pow_left₀ (Real.exp_pos 1).le h4 _
    _ ≤ T (k + 2) M := by unfold T; exact_mod_cast h1

end bounded_height_finiteness
