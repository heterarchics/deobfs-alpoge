import Mathlib

set_option autoImplicit false
namespace transcendence_main_conjectures.W
def iterated_ack (k j x : ℕ) : ℕ := (ack k)^[j] x
variable {k k' j j' x x' a b C : ℕ}
theorem iterated_ack_unfold : iterated_ack k j x = (ack k)^[j] x := rfl
theorem iterated_ack_succ : iterated_ack k (j + 1) x = ack k (iterated_ack k j x) := Function.iterate_succ_apply' _ j x
theorem iterated_ack_add : iterated_ack k j (iterated_ack k j' x) = iterated_ack k (j + j') x := (Function.iterate_add_apply _ j j' x).symm
theorem iterated_ack_ge_self : x ≤ iterated_ack k j x := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right k x).le) j x
theorem iterated_ack_monotone (e : k ≤ k') (h : j ≤ j') (h' : x ≤ x') : iterated_ack k j x ≤ iterated_ack k' j' x' := ((ack_mono_right k).iterate_le_of_le (fun y => ack_mono_left y e) j x).trans
  (((ack_mono_right k').iterate j h').trans (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right k' x).le) h x'))
theorem iterated_ack_bound : iterated_ack k j x ≤ ack (k + 1) (j + x) := by
  induction j with
  | zero => exact (Nat.zero_add x).symm ▸ (lt_ack_right _ _).le
  | succ n ih =>
    rw [iterated_ack_succ, Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right _ ih
theorem linear_le_two_pow : 2 ^ x ≤ ack 3 x := by
  have := Nat.one_le_two_pow (n := x)
  rw [ack_three, pow_add]
  omega
theorem sigma_tendsto_at_top (e : 6 ≤ k) : (x + 2) ^ (x + 2) ≤ ack k x ∧ 250 ≤ ack k x := by
  have p : iterated_ack 3 3 x ≤ ack k x := iterated_ack_bound.trans (((ack_mono_right 4 (by have := add_lt_ack (4 + 1) x; omega)).trans_eq (ack_succ_succ 4 x).symm).trans
    ((ack_succ_right_le_ack_succ_left 5 x).trans (ack_mono_left x e)))
  have q : 2 * x + 4 ≤ ack 3 x := by
    have := ack_strictMono_left x (show 2 < 3 by omega)
    simp only [ack_two] at this
    omega
  have t : x + 2 ≤ 2 ^ (x + 2) := Nat.lt_two_pow_self.le
  have r : (x + 2) * (x + 2) ≤ ack 3 (ack 3 x) := (Nat.mul_le_mul t t).trans ((pow_add 2 _ _).symm.trans_le ((Nat.pow_le_pow_right two_pos (by omega)).trans linear_le_two_pow))
  refine ⟨(Nat.pow_le_pow_left t _).trans ((pow_mul 2 _ _).symm.trans_le ((Nat.pow_le_pow_right two_pos r).trans (linear_le_two_pow.trans p))), le_trans ?_ p⟩
  have s : 16 ≤ ack 3 (ack 3 x) := (Nat.pow_le_pow_right two_pos (show 4 ≤ ack 3 x by omega)).trans linear_le_two_pow
  exact le_trans (by norm_num) ((Nat.pow_le_pow_right two_pos s).trans linear_le_two_pow)
attribute [irreducible] iterated_ack
abbrev E := iterated_ack 7
abbrev bounded_by_m (k j x a : ℕ) : Prop := a ≤ iterated_ack k j x
namespace bounded_by_m
theorem le_of_le_R (h : a ≤ x := by omega) : bounded_by_m k j x a := h.trans iterated_ack_ge_self
theorem mono (h : bounded_by_m k j x a) (e : j ≤ j' := by norm_num) : bounded_by_m k j' x a := h.trans (iterated_ack_monotone le_rfl e le_rfl)
theorem ack_le_add_iter (h : C ≤ iterated_ack k' j' a) (ha : bounded_by_m k j x a) (e : k' ≤ k := by omega) : bounded_by_m k (j' + j) x C := (h.trans (iterated_ack_monotone e le_rfl ha)).trans_eq iterated_ack_add
theorem le_of_le_default (h : a ≤ 250 := by norm_num) (e : 6 ≤ k := by omega) : bounded_by_m k (j + 1) x a := (h.trans (sigma_tendsto_at_top e).2).trans_eq iterated_ack_succ.symm
theorem pow (ha : bounded_by_m k j x a) (hb : bounded_by_m k j x b) (e : 6 ≤ k := by omega) : bounded_by_m k (j + 1) x (a ^ b) :=
  ((Nat.pow_le_pow_left (Nat.le_add_right_of_le ha) _).trans ((Nat.pow_le_pow_right (by omega) (Nat.le_add_right_of_le hb)).trans (sigma_tendsto_at_top e).1)).trans_eq iterated_ack_succ.symm
theorem le_sq_bound (h : a ≤ (iterated_ack k j x + 2) * (iterated_ack k j x + 2)) (e : 6 ≤ k) : bounded_by_m k (j + 1) x a :=
  (h.trans ((pow_two _).symm.trans_le ((Nat.pow_le_pow_right (by omega) (by omega)).trans (sigma_tendsto_at_top e).1))).trans_eq iterated_ack_succ.symm
theorem mul (ha : bounded_by_m k j x a) (hb : bounded_by_m k j x b) (e : 6 ≤ k := by omega) : bounded_by_m k (j + 1) x (a * b) := le_sq_bound (Nat.mul_le_mul (Nat.le_add_right_of_le ha) (Nat.le_add_right_of_le hb)) e
theorem add (ha : bounded_by_m k j x a) (hb : bounded_by_m k j x b) (e : 6 ≤ k := by omega) : bounded_by_m k (j + 1) x (a + b) := le_sq_bound (by nlinarith) e
theorem step_succ (ha : bounded_by_m k j x a) (h : b ≤ 4 := by omega) (e : 6 ≤ k := by omega) : bounded_by_m k (j + 1) x (a + b) := le_sq_bound (by nlinarith) e
theorem factorial_2 (ha : bounded_by_m k j x a) (e : 6 ≤ k := by omega) : bounded_by_m k (j + 1) x a.factorial := (Nat.factorial_le_pow a).trans (pow ha ha e)
theorem max (ha : bounded_by_m k j x a) (hb : bounded_by_m k j x b) : bounded_by_m k j x (max a b) := max_le ha hb
theorem cross_level (h : C ≤ iterated_ack k b a) (ha : bounded_by_m (k + 1) j x a) (hb : bounded_by_m (k + 1) j x b) (e : 5 ≤ k := by omega) : bounded_by_m (k + 1) (j + 2) x C :=
  (h.trans (iterated_ack_bound.trans (ack_mono_right _ (add hb ha)))).trans_eq iterated_ack_succ.symm
theorem circle_map_with_pole (f : ℕ → ℕ) (h : ∀ i, f (i + 1) ≤ iterated_ack k j (f i)) (i : ℕ) : bounded_by_m k (j * i) (f 0) (f i) := by
  induction i with
  | zero => exact iterated_ack_ge_self
  | succ i ih => exact (ack_le_add_iter (h i) ih).mono (le_of_eq (by ring))
end bounded_by_m
example (s : ℕ) : (s + 2) ^ (s + 2) ^ 9 ≤ E (100 ^ 1) s := bounded_by_m.mono (j := 3) (.pow (.step_succ .le_of_le_R) (.pow (.step_succ .le_of_le_R) .le_of_le_default))
end transcendence_main_conjectures.W
