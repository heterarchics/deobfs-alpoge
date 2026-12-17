import Proofs.hilbert_degree_bound
set_option autoImplicit false

namespace hilbert_function_degree_bounds
def growth_param_conditions (R : ℕ) : Prop := 65536 ≤ R
theorem tower_succ_recurrence (k x : ℕ) : iterated_power_tower_bounded_height_finiteness (k + 1) x = 2 ^ iterated_power_tower_bounded_height_finiteness k x := rfl
theorem iterate_add_approximation_growth_bounds (a b x : ℕ) : iterated_power_tower_bounded_height_finiteness a (iterated_power_tower_bounded_height_finiteness b x) = iterated_power_tower_bounded_height_finiteness (a + b) x := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [tower_succ_recurrence, ih, Nat.add_right_comm, tower_succ_recurrence]
theorem iterate_monotone_approximation_growth_bounds {a b : ℕ} (h : a ≤ b) (x : ℕ) : iterated_power_tower_bounded_height_finiteness a x ≤ iterated_power_tower_bounded_height_finiteness b x :=
  monotone_nat_of_le_succ (f := fun k => iterated_power_tower_bounded_height_finiteness k x) (fun _ => Nat.lt_two_pow_self.le) h
theorem iterate_ge_self_approximation_growth_bounds (k x : ℕ) : x ≤ iterated_power_tower_bounded_height_finiteness k x := iterate_monotone_approximation_growth_bounds (Nat.zero_le k) x
theorem mono_right_2 (k : ℕ) {x y : ℕ} (h : x ≤ y) : iterated_power_tower_bounded_height_finiteness k x ≤ iterated_power_tower_bounded_height_finiteness k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right two_pos ih
theorem growth_param_conditions.mono {R galois_root_adjoin : ℕ} (h : growth_param_conditions R) (h2 : R ≤ galois_root_adjoin) : growth_param_conditions galois_root_adjoin := le_trans h h2
def Le (j R a : ℕ) : Prop := growth_param_conditions R → a ≤ iterated_power_tower_bounded_height_finiteness j R
theorem sq_le_two_pow_approximation_growth_bounds {x : ℕ} (h : growth_param_conditions x) : x * x ≤ 2 ^ x := by
  have h4 : 4 ≤ x := le_trans (by norm_num) h
  clear h
  induction x, h4 using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith
theorem growth_param_conditions.iterated_power_tower_bounded_height_finiteness {R : ℕ} (h : growth_param_conditions R) (j : ℕ) : growth_param_conditions (iterated_power_tower_bounded_height_finiteness j R) := h.mono (iterate_ge_self_approximation_growth_bounds j R)
namespace Le
variable {j R a b : ℕ}
theorem le_of_le_R (h : a ≤ R) : Le j R a := fun _ => h.trans (iterate_ge_self_approximation_growth_bounds j R)
theorem le_of_le_default (h : a ≤ 65536 := by norm_num) : Le j R a := fun hR => (h.trans hR).trans (iterate_ge_self_approximation_growth_bounds j R)
theorem le_of_le_x (h : a ≤ 65536) : Le j R a := le_of_le_default h
theorem Le_antitone (h : a ≤ b) (hb : Le j R b) : Le j R a := fun hR => h.trans (hb hR)
theorem mono {k : ℕ} (h : Le j R a) (hjk : j ≤ k := by norm_num) : Le k R a := fun hR => (h hR).trans (iterate_monotone_approximation_growth_bounds hjk R)
theorem mul (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a * b) := fun hR =>
  (Nat.mul_le_mul (ha hR) (hb hR)).trans (sq_le_two_pow_approximation_growth_bounds (hR.iterated_power_tower_bounded_height_finiteness j))
theorem add (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a + b) := fun hR => by
  have h1 := ha hR; have h2 := hb hR; have h3 := sq_le_two_pow_approximation_growth_bounds (hR.iterated_power_tower_bounded_height_finiteness j); have h4 : 65536 ≤ iterated_power_tower_bounded_height_finiteness j R := hR.iterated_power_tower_bounded_height_finiteness j
  rw [tower_succ_recurrence]; nlinarith
theorem pow (ha : Le j R a) (hb : Le j R b) : Le (j + 2) R (a ^ b) := fun hR => by
  calc a ^ b ≤ (2 ^ iterated_power_tower_bounded_height_finiteness j R) ^ b := Nat.pow_le_pow_left ((ha hR).trans Nat.lt_two_pow_self.le) b
    _ = 2 ^ (iterated_power_tower_bounded_height_finiteness j R * b) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ iterated_power_tower_bounded_height_finiteness (j + 1) R := Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ (hb hR)).trans (sq_le_two_pow_approximation_growth_bounds (hR.iterated_power_tower_bounded_height_finiteness j)))
theorem le_factorial (ha : Le j R a) : Le (j + 2) R a.factorial := (ha.pow ha).Le_antitone a.factorial_le_pow
theorem max (ha : Le j R a) (hb : Le j R b) : Le j R (max a b) := fun hR => max_le (ha hR) (hb hR)
theorem sub_2 (ha : Le j R a) : Le j R (a - b) := ha.Le_antitone (Nat.sub_le _ _)
theorem G_sum {ι : Type} {s : Finset ι} {f : ι → ℕ} (hs : Le j R s.card) (hf : ∀ i ∈ s, Le j R (f i)) :
    Le (j + 1) R (∑ i ∈ s, f i) := fun hR =>
  (Finset.sum_le_card_nsmul s f _ fun i hi => hf i hi hR).trans
    ((Nat.mul_le_mul_right _ (hs hR)).trans (sq_le_two_pow_approximation_growth_bounds (hR.iterated_power_tower_bounded_height_finiteness j)))
end Le
def bounded_by_approximation_growth_bounds (j R : ℕ) (x : ℝ) : Prop := ∃ a : ℕ, |x| ≤ a ∧ Le j R a
namespace bounded_by_approximation_growth_bounds
variable {j R b : ℕ} {x y : ℝ}
theorem le_of_le_R (h0 : 0 ≤ x) (h : x ≤ R) : bounded_by_approximation_growth_bounds j R x := ⟨R, by rwa [abs_of_nonneg h0], Le.le_of_le_R le_rfl⟩
theorem le_of_le_default (h : |x| ≤ 65536 := by norm_num) : bounded_by_approximation_growth_bounds j R x := ⟨65536, by exact_mod_cast h, Le.le_of_le_default⟩
theorem bounded_of_le (h : Le j R b) : bounded_by_approximation_growth_bounds j R b := ⟨b, (Nat.abs_cast b).le, h⟩
theorem Le_antitone (h : |x| ≤ |y|) (hy : bounded_by_approximation_growth_bounds j R y) : bounded_by_approximation_growth_bounds j R x := let ⟨a, h1, h2⟩ := hy; ⟨a, h.trans h1, h2⟩
theorem mono {k : ℕ} (h : bounded_by_approximation_growth_bounds j R x) (hjk : j ≤ k := by norm_num) : bounded_by_approximation_growth_bounds k R x :=
  let ⟨a, h1, h2⟩ := h; ⟨a, h1, h2.mono hjk⟩
theorem add (hx : bounded_by_approximation_growth_bounds j R x) (hy : bounded_by_approximation_growth_bounds j R y) : bounded_by_approximation_growth_bounds (j + 1) R (x + y) :=
  let ⟨a, h1, h2⟩ := hx; let ⟨b, h3, h4⟩ := hy
  ⟨a + b, (abs_add_le _ _).trans (by push_cast; linarith), h2.add h4⟩
theorem mul (hx : bounded_by_approximation_growth_bounds j R x) (hy : bounded_by_approximation_growth_bounds j R y) : bounded_by_approximation_growth_bounds (j + 1) R (x * y) :=
  let ⟨a, h1, h2⟩ := hx; let ⟨b, h3, h4⟩ := hy
  ⟨a * b, by rw [abs_mul]; push_cast; gcongr, h2.mul h4⟩
theorem pow (hx : bounded_by_approximation_growth_bounds j R x) (hb : Le j R b) : bounded_by_approximation_growth_bounds (j + 2) R (x ^ b) :=
  let ⟨a, h1, h2⟩ := hx
  ⟨a ^ b, by rw [abs_pow]; push_cast; gcongr, h2.pow hb⟩
theorem max (hx : bounded_by_approximation_growth_bounds j R x) (hy : bounded_by_approximation_growth_bounds j R y) : bounded_by_approximation_growth_bounds j R (max x y) := by
  rcases max_choice x y with h | h <;> rwa [h]
theorem abs_approximability (hx : bounded_by_approximation_growth_bounds j R x) : bounded_by_approximation_growth_bounds j R |x| := hx.Le_antitone (abs_abs x).le
theorem exp (hx : bounded_by_approximation_growth_bounds j R x) : bounded_by_approximation_growth_bounds (j + 2) R (Real.exp x) :=
  let ⟨a, h1, h2⟩ := hx
  ⟨3 ^ a, by
    rw [Real.abs_exp]; push_cast
    calc Real.exp x ≤ Real.exp (a * 1) := Real.exp_le_exp.2 (by rw [mul_one]; exact (le_abs_self x).trans h1)
      _ = Real.exp 1 ^ a := Real.exp_nat_mul 1 a
      _ ≤ 3 ^ a := by gcongr; exact (Real.exp_one_lt_d9.trans (by norm_num)).le, Le.pow Le.le_of_le_default h2⟩
theorem ceil_2 (hx : bounded_by_approximation_growth_bounds j R x) : Le j R ⌈x⌉₊ :=
  let ⟨_, h1, h2⟩ := hx; h2.Le_antitone (Nat.ceil_le.2 ((le_abs_self x).trans h1))
end bounded_by_approximation_growth_bounds

def T (k x : ℕ) : ℕ := iterated_power_tower_bounded_height_finiteness k (x + 65536)
theorem shifted_iterate_satisfies_predicate (k x : ℕ) : growth_param_conditions (T k x) := (Nat.le_add_left _ _).trans (iterate_ge_self_approximation_growth_bounds k _)
theorem shifted_iterate_le_self (k x : ℕ) : x ≤ T k x := (Nat.le_add_right _ _).trans (iterate_ge_self_approximation_growth_bounds k _)
theorem shifted_iterate_monotone {j k x y : ℕ} (h : j ≤ k) (h' : x ≤ y) : T j x ≤ T k y :=
  (iterate_monotone_approximation_growth_bounds h _).trans (mono_right_2 _ (Nat.add_le_add_right h' _))
theorem T_monotone_in_both_args {a j k x y : ℕ} (h : a ≤ T j x) (hjk : j ≤ k := by omega) (hxy : x ≤ y := by omega) : a ≤ T k y :=
  h.trans (shifted_iterate_monotone hjk hxy)
theorem T_lower_bound_via_x {a x : ℕ} (k : ℕ) (h : a ≤ x := by omega) : a ≤ T k x := h.trans (shifted_iterate_le_self k x)
theorem T_inequality_via_sum_indices {a n x : ℕ} (j k : ℕ) (h : Le j (T k x) a) (hn : j + k ≤ n := by omega) : a ≤ T n x :=
  T_monotone_in_both_args ((h (shifted_iterate_satisfies_predicate k x)).trans_eq (iterate_add_approximation_growth_bounds j k _)) hn le_rfl
theorem ninety_nine_le_E_succ {a : ℝ} {n x : ℕ} (j k : ℕ) (h : bounded_by_approximation_growth_bounds j (T k x) a) (hn : j + k ≤ n := by omega) : a ≤ T n x :=
  let ⟨_, h1, h2⟩ := h; ((le_abs_self a).trans h1).trans (Nat.cast_le.2 (T_inequality_via_sum_indices j k h2 hn))
theorem Le.T {j R a : ℕ} (k : ℕ) (h : Le j R a) : Le (k + (j + 1)) R (T k a) := fun hR =>
  (mono_right_2 k ((h.add Le.le_of_le_default) hR)).trans_eq (iterate_add_approximation_growth_bounds _ _ _)
theorem tower_le_monotone {j k x y : ℕ} (h : y ≤ T k x) : T j y ≤ T (j + k + 1) x := T_inequality_via_sum_indices (j + (0 + 1)) k ((Le.le_of_le_R h).T j)
theorem iterate_tower_bound (j n x : ℕ) : (T j)^[n] x ≤ T ((j + 1) * n) x := by
  induction n with
  | zero => exact shifted_iterate_le_self _ _
  | succ n ih => rw [Function.iterate_succ_apply']; exact T_monotone_in_both_args (tower_le_monotone ih) (le_of_eq (by ring))
theorem add_le_aux_function (k x : ℕ) : x + k ≤ iterated_power_tower_bounded_height_finiteness k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt Nat.lt_two_pow_self)
theorem tower_function_upper_bound (k x : ℕ) : T k x ≤ iterated_power_tower_bounded_height_finiteness (k + x + 4) 1 := by
  rw [← iterate_add_approximation_growth_bounds, ← iterate_add_approximation_growth_bounds, T, add_comm]
  exact mono_right_2 _ (add_le_aux_function x _)

example {x a b : ℕ} (ha : a ≤ x) (hb : b ≤ T 3 x) : (a + 2) ^ b * b.factorial + 7 ≤ T 20 x := by
  have ha := T_lower_bound_via_x 3 ha
  refine T_inequality_via_sum_indices 9 3 ?_
  repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (apply Le.le_of_le_x; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial

end hilbert_function_degree_bounds
