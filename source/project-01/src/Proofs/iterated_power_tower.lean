import Proofs.schmidt_subspace_approximation

set_option autoImplicit false
namespace approximation_growth_bounds

theorem eval_split_head_tail (k x : ℕ) : iterated_power_tower_bounded_height_finiteness k x = zero_count_main.iterated_power_tower_bounded_height_finiteness k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterated_power_tower_bounded_height_finiteness, zero_count_main.iterated_power_tower_bounded_height_finiteness, ih]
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
theorem E_succ_eq (k R : ℕ) : E (k + 1) R = iterated_power_tower_bounded_height_finiteness (E k R) (E k R) := rfl
theorem E_zero_equals_identity (R : ℕ) : E 0 R = R := rfl
theorem E_add_cancel (a b R : ℕ) : E a (E b R) = E (a + b) R := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [E_succ_eq, ih, Nat.add_right_comm, E_succ_eq]
theorem E_mono_left {a b : ℕ} (h : a ≤ b) (R : ℕ) : E a R ≤ E b R :=
  monotone_nat_of_le_succ (f := fun k => E k R) (fun _ => iterate_ge_self_approximation_growth_bounds _ _) h
theorem E_geq_R_monotone_lower_bound (k R : ℕ) : R ≤ E k R := E_mono_left (Nat.zero_le k) R
theorem E_mono_right (k : ℕ) {R R' : ℕ} (h : R ≤ R') : E k R ≤ E k R' := by
  induction k with
  | zero => exact h
  | succ k ih => exact (iterate_monotone_approximation_growth_bounds ih _).trans (mono_right_2 _ ih)
theorem growth_param_conditions.mono {R R' : ℕ} (h : growth_param_conditions R) (h' : R ≤ R') : growth_param_conditions R' := le_trans h h'
theorem growth_param_conditions.E {R : ℕ} (h : growth_param_conditions R) (k : ℕ) : growth_param_conditions (E k R) := h.mono (E_geq_R_monotone_lower_bound k R)
theorem up {a j k R : ℕ} (h : a ≤ E j R) (hjk : j ≤ k := by norm_num) : a ≤ E k R := h.trans (E_mono_left hjk R)
theorem T_lower_bound_via_x {a R : ℕ} (k : ℕ) (h : a ≤ R) : a ≤ E k R := h.trans (E_geq_R_monotone_lower_bound k R)
theorem le_E_up_real {x : ℝ} {j k R : ℕ} (h : x ≤ E j R) (hjk : j ≤ k := by norm_num) : x ≤ E k R :=
  h.trans (Nat.cast_le.2 (E_mono_left hjk R))
theorem le_R_implies_le_E_real {x : ℝ} {R : ℕ} (k : ℕ) (h : x ≤ R) : x ≤ E k R := h.trans (Nat.cast_le.2 (E_geq_R_monotone_lower_bound k R))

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
theorem hensel_derivative_val_one_factorization {k R a : ℕ} (hR : growth_param_conditions R) (h : Le 99 (E k R) a) : a ≤ E (k + 1) R :=
  (h (hR.E k)).trans (iterate_monotone_approximation_growth_bounds (le_trans (by norm_num) (hR.E k)) _)
theorem le_one_of_le_enum {R a : ℕ} (hR : growth_param_conditions R) (h : Le 99 R a) : a ≤ E 1 R := hensel_derivative_val_one_factorization (k := 0) hR h
theorem subexponential_growth_iterate {R n : ℕ} (hR : growth_param_conditions R) (hn : n ≤ R) : iterated_power_tower_bounded_height_finiteness (99 * n) R ≤ E 2 R :=
  (iterate_monotone_approximation_growth_bounds (le_one_of_le_enum hR ((Le.mul Le.le_of_le_default (Le.le_of_le_R hn) : Le 1 R _).mono)) R).trans (mono_right_2 _ (E_geq_R_monotone_lower_bound 1 R))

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
theorem ninety_nine_le_E_succ {k R : ℕ} {x : ℝ} (hR : growth_param_conditions R) (h : bounded_by_approximation_growth_bounds 99 (E k R) x) : x ≤ E (k + 1) R :=
  let ⟨_, h1, h2⟩ := h; ((le_abs_self x).trans h1).trans (Nat.cast_le.2 (hensel_derivative_val_one_factorization hR h2))

example {R a b : ℕ} (hR : growth_param_conditions R) (ha : a ≤ R) (hb : b ≤ E 3 R) : (a + 2) ^ b * b.factorial + 7 ≤ E 5 R := by
  have ha := T_lower_bound_via_x 4 ha
  have hb : b ≤ E 4 R := up hb
  refine hensel_derivative_val_one_factorization hR ?_
  repeat' first | exact Le.le_of_le_R ha | exact Le.le_of_le_R hb | (apply Le.le_of_le_x; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial

theorem good_basis_data.sigma_tendsto_at_top {g M b : ℕ} (h : good_basis_data g M b) : growth_param_conditions b :=
  le_trans (le_trans (show 65536 ≤ iterated_power_tower_bounded_height_finiteness 2 4 from le_rfl) ((mono_right_2 2 (by omega)).trans (iterate_monotone_approximation_growth_bounds (by norm_num) _)))
    (h.low.trans h.le.1)
theorem good_basis_data.g_le_b {g M b : ℕ} (h : good_basis_data g M b) : g ≤ b :=
  (Nat.le_add_right g 8).trans ((iterate_ge_self_approximation_growth_bounds 3 _).trans (h.low.trans h.le.1))
theorem good_basis_data.to_nat_primrec {g M b : ℕ} (h : good_basis_data g M b) : 0 < M := h.fin_prod_embedding.1

end approximation_growth_bounds
