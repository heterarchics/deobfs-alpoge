import Proofs.relation_preservation_diophantine

set_option autoImplicit false
namespace diophantine_approximation_bounds_7
open fast_growing_bounds_algebraic (growth_param_conditions A fast_growing_structure iterate_99 one_le_pow_2 vanishing_ideal_cone_geometry)
open approximation_growth_bounds (E)
variable {F : ℕ → ℕ} {R R' k m n : ℕ}
theorem growth_bound_by_ackermann (k x : ℕ) : approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    have e : ack 4 (x + (k + 1)) = ack 3 (ack 4 (x + k)) := ack_succ_succ 3 _
    have := Nat.pow_le_pow_right two_pos ih
    have h : 1 ≤ 2 ^ ack 4 (x + k) := Nat.one_le_two_pow
    rw [e, ack_three, pow_add, approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness]; omega
theorem E_ack6_shift (k R : ℕ) : E k R ≤ ack 5 (R + 2 * k) := by
  induction k with
  | zero => exact (lt_ack_right 5 R).le
  | succ k ih =>
    have e : ∀ y, ack 5 (y + 1) = ack 4 (ack 5 y) := ack_succ_succ 4
    have := ack_mono_left (E k R) (show 2 ≤ 4 by norm_num)
    simp only [ack_two] at this
    rw [show R + 2 * (k + 1) = R + 2 * k + 1 + 1 by ring, e, e]
    exact (growth_bound_by_ackermann _ _).trans (ack_mono_right 4 ((show E k R + E k R ≤ _ by omega).trans (this.trans (ack_mono_right 4 ih))))
theorem ekR_bound_by_ackermann6 (h : 2 * k ≤ R) (h0 : 0 < R) : E k R ≤ ack 6 R := by
  obtain ⟨R, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  have := ack_mono_left R (show 2 ≤ 6 by norm_num)
  simp only [ack_two] at this
  exact ((E_ack6_shift _ _).trans (ack_mono_right 5 (show _ ≤ ack 6 R by omega))).trans (ack_succ_succ 5 R).ge
theorem ackermann_level_ordering (h : m ≤ n) (R : ℕ) : A m R ≤ A n R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem integral_element_ring_monotone {z : ℂ} (h : vanishing_ideal_cone_geometry R z) (l : R ≤ R') : vanishing_ideal_cone_geometry R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
variable (g : fast_growing_structure F)
include g
theorem F_strictly_exceeds_identity (R : ℕ) : R < F R := (lt_ack_right 6 R).trans_le ((ackermann_level_ordering (m := 1) (n := 9) (by norm_num) R).trans (g.le R))
theorem iterate_F_monotone_diophantine_approximation_bounds_8 (h : m ≤ n) (R : ℕ) : F^[m] R ≤ F^[n] R := Function.monotone_iterate_of_id_le (fun x => (F_strictly_exceeds_identity g x).le) h R
theorem iterate_F_succ_bound (h : R' ≤ F^[m] R) : F R' ≤ F^[m + 1] R := (g.mono h).trans (Function.iterate_succ_apply' F m R).ge
theorem iterate_bound_step_diophantine_approximation_bounds_8 (b : growth_param_conditions R') (h : R' ≤ F^[m] R) (l : k ≤ 999 := by norm_num) : E k R' ≤ F^[m + 1] R :=
  have : 65536 ≤ R' := b
  (((ekR_bound_by_ackermann6 (by omega) (by omega)).trans (ackermann_level_ordering (m := 1) (n := 9) (by norm_num) R')).trans (g.le R')).trans (iterate_F_succ_bound g h)
theorem A_9i_le_iterated_F (n R : ℕ) : A (9 * n) R ≤ F^[n] R := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [show 9 * (n + 1) = 9 + 9 * n by ring, A, Function.iterate_add_apply]
    exact (g.le _).trans (iterate_F_succ_bound g ih)
theorem iterate_le_fixed_point (h : m ≤ 99 * (R + 1)) : F^[m] R ≤ fast_growing_bounds_algebraic.one_le_pow_2 (iterate_99 F) R := by
  rw [fast_growing_bounds_algebraic.one_le_pow_2, iterate_99, ← Function.iterate_mul]
  exact iterate_F_monotone_diophantine_approximation_bounds_8 g (h.trans (Nat.mul_le_mul_left _ ((F_strictly_exceeds_identity g R).trans_le (iterate_F_monotone_diophantine_approximation_bounds_8 (m := 1) (n := 99) g (by norm_num) R)))) R
theorem g_implies_g_iterated : fast_growing_structure (iterate_99 F) := ⟨g.mono.iterate 99, fun R => (g.le R).trans (iterate_F_monotone_diophantine_approximation_bounds_8 (m := 1) (n := 99) g (by norm_num) R)⟩
theorem g_implies_g : fast_growing_structure (fast_growing_bounds_algebraic.one_le_pow_2 F) := ⟨fun _ _ h => (g.mono.iterate _ h).trans (iterate_F_monotone_diophantine_approximation_bounds_8 g (g.mono h) _),
  fun R => (g.le R).trans (iterate_F_monotone_diophantine_approximation_bounds_8 (m := 1) g (Nat.zero_lt_of_lt (F_strictly_exceeds_identity g R)) R)⟩
end diophantine_approximation_bounds_7
