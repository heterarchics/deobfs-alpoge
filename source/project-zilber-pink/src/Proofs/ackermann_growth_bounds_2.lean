import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace fast_growing_bounds_algebraic.N

def iterate_le_g_r (F : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := F^[k]
variable {F G : ℕ → ℕ} {i j k R R' a b : ℕ} {x y : ℝ}
theorem tower_one_lower_bound (b : ℕ) : 2 ^ 2 ^ (b + 5) ≤ ack 6 b := by
  have h : ∀ n, 2 ^ n ≤ ack 3 n := fun n => by rw [ack_three, pow_add]; have := Nat.one_le_two_pow (n := n); omega
  calc 2 ^ 2 ^ (b + 5) ≤ ack 3 (ack 3 (ack 4 b)) := (h _).trans (ack_mono_right 3 ((h _).trans (ack_mono_right 3 (by
        have := add_add_one_le_ack 4 b; omega))))
    _ = ack 4 (b + 1 + 1) := by rw [ack_succ_succ 3, ack_succ_succ 3]
    _ ≤ _ := (ack_succ_right_le_ack_succ_left _ _).trans (ack_succ_right_le_ack_succ_left _ _)
theorem approximate_function (b : ℕ) : (b + 3) ^ (b + 3) ≤ 2 ^ 2 ^ (b + 5) := by
  have h : (b + 3) * (b + 3) ≤ 2 ^ (b + 5) := by
    induction b with
    | zero => simp
    | succ b h => rw [show b + 1 + 5 = b + 5 + 1 from rfl, pow_succ]; nlinarith
  exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos h))
class Sc (F : ℕ → ℕ) : Prop where
  mono : Monotone F
  le : ∀ b, 2 ^ 2 ^ (b + 5) ≤ F b
class ackermann_dominating_class (F : ℕ → ℕ) : Prop where le : ∀ b, ack 6 b ≤ F b
variable [γ : Sc F]
omit γ in
theorem iterate_succ_ackermann_growth_bounds_4 (k R : ℕ) : iterate_le_g_r F (k + 1) R = F (iterate_le_g_r F k R) := Function.iterate_succ_apply' _ _ _
omit γ in
theorem shift_add_growth_bound_predicates (j i R : ℕ) : iterate_le_g_r F (i + j) R = iterate_le_g_r F j (iterate_le_g_r F i R) := by rw [add_comm]; exact Function.iterate_add_apply _ _ _ _
theorem tower_index_monotone (k : ℕ) (h : R ≤ R') : iterate_le_g_r F k R ≤ iterate_le_g_r F k R' := γ.mono.iterate k h
theorem bound_A_monotone (k R : ℕ) : R ≤ iterate_le_g_r F k R := Function.id_le_iterate_of_id_le (fun n =>
  (le_self_add.trans (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self).le).trans (γ.le n)) k R
class has_real_valuation_class (α : Type) where entropy_bound_m : α → ℝ
instance : has_real_valuation_class ℕ := ⟨(↑)⟩
instance : has_real_valuation_class ℝ := ⟨abs⟩
instance : has_real_valuation_class ℤ := ⟨fun z => z.natAbs⟩
instance : has_real_valuation_class ℚ := ⟨fun q => (max q.num.natAbs q.den : ℕ)⟩
variable {α : Type} [has_real_valuation_class α] {c : α} {P Q : α → Prop}
class seminorm_structure (G : semiOutParam (ℕ → ℕ)) (R : semiOutParam ℕ) (c : α) : Prop where le : has_real_valuation_class.entropy_bound_m c ≤ G R
class bounded_by_iterated (F : ℕ → ℕ) (k R : ℕ) (c : α) : Prop where le : has_real_valuation_class.entropy_bound_m c ≤ iterate_le_g_r F k R
class nat_le_mul_class (j k : ℕ) (i : outParam ℕ) : Prop where eq : k = i + j
class hypothesis_structure_nonzero_weights (b : Bool) : Prop where eq : b = true
instance : hypothesis_structure_nonzero_weights (no_index true) := ⟨rfl⟩
class monotone_predicate_le (R c : ℕ) : Prop where le : c ≤ R
inductive exists_bounded_witness_ackermann_growth_bounds_4 (G : ℕ → ℕ) (R : ℕ) (P : α → Prop) : Prop
  | intro (c : α) [n : seminorm_structure G R c] (h : P c) : exists_bounded_witness_ackermann_growth_bounds_4 G R P
instance : nat_le_mul_class j (no_index (i + j)) i := ⟨rfl⟩
instance [h : monotone_predicate_le b a] : monotone_predicate_le (R + b) a := ⟨h.le.trans le_add_self⟩
instance [h : monotone_predicate_le b a] : monotone_predicate_le (b + R) a := ⟨h.le.trans le_self_add⟩
instance : monotone_predicate_le a a := ⟨le_rfl⟩
theorem bounded_by_iterated.lift_compat_map_eq (h : bounded_by_iterated F k R a) : a ≤ iterate_le_g_r F k R := Nat.cast_le.1 h.le
theorem bounded_by_iterated.of_exists_and_bound (h : a ≤ iterate_le_g_r F k R) : bounded_by_iterated F k R a := ⟨Nat.cast_le.2 h⟩
theorem bounded_by_iterated.up (h : has_real_valuation_class.entropy_bound_m c ≤ ((iterate_le_g_r F k R : ℝ) + 3) ^ (iterate_le_g_r F k R + 3)) : bounded_by_iterated F (k + 1) R c := ⟨h.trans (by
  rw [iterate_succ_ackermann_growth_bounds_4]; exact_mod_cast (approximate_function _).trans (γ.le _))⟩
theorem bounded_by_iterated.tower_step_of_pair (h : has_real_valuation_class.entropy_bound_m c ≤ ((iterate_le_g_r F k R : ℝ) + 3) ^ 2) : bounded_by_iterated F (k + 1) R c :=
  .up (h.trans (pow_le_pow_right₀ (by linarith [(iterate_le_g_r F k R).cast_nonneg (α := ℝ)]) (by omega)))
set_option synthInstance.checkSynthOrder false in
instance [hypothesis_structure_nonzero_weights (Nat.ble k k)] [h : bounded_by_iterated F k R c] : seminorm_structure (iterate_le_g_r F k) R c := ⟨h.le⟩
instance (priority := 9) bounded_by_iterated.cyclic_shift_option [h : seminorm_structure id R' c] [h' : bounded_by_iterated F k R R'] : bounded_by_iterated F k R c := ⟨h.le.trans h'.le⟩
instance (priority := 10) bounded_by_iterated.le_of_le_R [h : seminorm_structure (iterate_le_g_r F j) R' c] [e : nat_le_mul_class j k i] [h' : bounded_by_iterated F i R R'] : bounded_by_iterated F k R c :=
  ⟨h.le.trans (Nat.cast_le.2 (by rw [e.eq, shift_add_growth_bound_predicates]; exact tower_index_monotone j h'.lift_compat_map_eq))⟩
instance (priority := 11) bounded_by_iterated.aeval_composition_eval_inverse [h : seminorm_structure F R' c] [h' : bounded_by_iterated F k R R'] : bounded_by_iterated F (k + 1) R c :=
  ⟨h.le.trans (Nat.cast_le.2 (by rw [iterate_succ_ackermann_growth_bounds_4]; exact γ.mono h'.lift_compat_map_eq))⟩
instance (priority := 20) [h : monotone_predicate_le R a] : bounded_by_iterated F k R a := .of_exists_and_bound (h.le.trans (bound_A_monotone k R))
instance (priority := high) [e : hypothesis_structure_nonzero_weights (Nat.ble a 4000000000)] : bounded_by_iterated F (k + 1) R a := .of_exists_and_bound (by
  have : 2 ^ 2 ^ 5 ≤ 2 ^ 2 ^ (iterate_le_g_r F k R + 5) := by gcongr; omega
  rw [iterate_succ_ackermann_growth_bounds_4]; exact le_trans (le_trans (show a ≤ _ by have := Nat.le_of_ble_eq_true e.eq; omega) this) (γ.le _))
section
variable [h : bounded_by_iterated F k R x] [h' : bounded_by_iterated F k R y] [u : bounded_by_iterated F k R a] [v : bounded_by_iterated F k R b]
instance bounded_by_iterated.add : bounded_by_iterated F (k + 1) R (x + y) := .tower_step_of_pair ((abs_add_le _ _).trans (by
  have : |x| ≤ _ := h.le; have : |y| ≤ _ := h'.le; nlinarith [(iterate_le_g_r F k R).cast_nonneg (α := ℝ)]))
instance bounded_by_iterated.mul : bounded_by_iterated F (k + 1) R (x * y) := .tower_step_of_pair ((abs_mul _ _).trans_le (by
  have : |x| ≤ _ := h.le; have : |y| ≤ _ := h'.le; rw [sq]; gcongr <;> linarith))
instance bounded_by_iterated.pow : bounded_by_iterated F (k + 1) R (x ^ a) := .up ((abs_pow _ _).trans_le ((pow_le_pow_left₀ (abs_nonneg _) (h.le.trans (le_add_of_nonneg_right
  zero_le_three)) _).trans (pow_le_pow_right₀ (by linarith [(iterate_le_g_r F k R).cast_nonneg (α := ℝ)]) (u.lift_compat_map_eq.trans le_self_add))))
instance bounded_by_iterated.bounded_of_le : bounded_by_iterated F k R (a : ℝ) := ⟨(Nat.abs_cast a).trans_le u.le⟩
omit u in
theorem bounded_by_iterated.p_adics_uncountable (u : bounded_by_iterated F k R (a : ℝ)) : bounded_by_iterated F k R a := ⟨(Nat.abs_cast a).ge.trans u.le⟩
instance : bounded_by_iterated F k R (-x) := ⟨(abs_neg x).trans_le h.le⟩
instance : bounded_by_iterated F k R |x| := ⟨(abs_abs x).trans_le h.le⟩
instance : bounded_by_iterated F (k + 1) R (x - y) := sub_eq_add_neg x y ▸ inferInstance
instance : bounded_by_iterated F k R (max x y) := max_rec' (bounded_by_iterated F k R) h h'
instance : bounded_by_iterated F k R ⌈x⌉₊ := .of_exists_and_bound (Nat.ceil_le.2 ((le_abs_self x).trans h.le))
instance : bounded_by_iterated F k R ⌊x⌋₊ := .of_exists_and_bound ((Nat.floor_le_ceil x).trans (bounded_by_iterated.lift_compat_map_eq inferInstance))
instance : bounded_by_iterated F (k + 1) R (Real.exp x) := .up ((abs_of_pos (Real.exp_pos x)).trans_le ((Real.exp_le_exp.2 ((le_abs_self x).trans
  (h.le.trans (Nat.cast_le.2 le_self_add)))).trans ((Real.exp_one_pow _).ge.trans (pow_le_pow_left₀ (Real.exp_pos 1).le
    (by linarith [(iterate_le_g_r F k R).cast_nonneg (α := ℝ), Real.exp_one_lt_three]) _))))
instance : bounded_by_iterated F (k + 1) R (a + b) := .p_adics_uncountable (Nat.cast_add (R := ℝ) a b ▸ inferInstance)
instance : bounded_by_iterated F (k + 1) R (a * b) := .p_adics_uncountable (Nat.cast_mul (α := ℝ) a b ▸ inferInstance)
instance : bounded_by_iterated F (k + 1) R (a ^ b) := .p_adics_uncountable (Nat.cast_pow (α := ℝ) a b ▸ inferInstance)
instance : bounded_by_iterated F (k + 1) R a.succ := .tower_step_of_pair ((Nat.cast_succ a).trans_le (by have : (a : ℝ) ≤ _ := u.le; nlinarith [(iterate_le_g_r F k R).cast_nonneg (α := ℝ)]))
instance : bounded_by_iterated F (k + 1) R a.factorial := .of_exists_and_bound (a.factorial_le_pow.trans (bounded_by_iterated.lift_compat_map_eq inferInstance))
instance : bounded_by_iterated F (k + 1) R (a.choose b) := .of_exists_and_bound ((Nat.choose_le_pow a b).trans (bounded_by_iterated.lift_compat_map_eq inferInstance))
instance : bounded_by_iterated F k R (max a b) := max_rec' (bounded_by_iterated F k R) u v
omit v
instance : bounded_by_iterated F k R (a - b) := .of_exists_and_bound ((Nat.sub_le a b).trans u.lift_compat_map_eq)
instance : bounded_by_iterated F k R (a / b) := .of_exists_and_bound ((Nat.div_le_self a b).trans u.lift_compat_map_eq)
end
instance [a.AtLeastTwo] [u : bounded_by_iterated F k R (OfNat.ofNat a : ℕ)] : bounded_by_iterated F k R (no_index (OfNat.ofNat a : ℝ)) := bounded_by_iterated.bounded_of_le (u := u)
instance : bounded_by_iterated F k R (0 : ℝ) := ⟨abs_zero.trans_le (Nat.cast_nonneg _)⟩
instance : bounded_by_iterated F (k + 1) R (1 : ℝ) := Nat.cast_one (R := ℝ) ▸ inferInstance
instance : bounded_by_iterated F (k + 1) R Real.pi := ⟨(abs_of_pos Real.pi_pos).trans_le (Real.pi_le_four.trans (by
  exact_mod_cast (inferInstance : bounded_by_iterated F (k + 1) R 4).lift_compat_map_eq))⟩
section
variable {z : ℤ} {q : ℚ}
instance [h : bounded_by_iterated F k R x] [bounded_by_iterated F k R y⁻¹] : bounded_by_iterated F (k + 1) R (x / y) := (div_eq_mul_inv x y).symm ▸ inferInstance
instance [h : bounded_by_iterated F k R x] : bounded_by_iterated F k R x⁻¹⁻¹ := (inv_inv x).symm ▸ h
instance [bounded_by_iterated F k R x⁻¹] [bounded_by_iterated F k R y⁻¹] : bounded_by_iterated F (k + 1) R (x * y)⁻¹ := (mul_inv x y).symm ▸ inferInstance
instance [bounded_by_iterated F k R x⁻¹] [bounded_by_iterated F k R y] : bounded_by_iterated F (k + 1) R (x / y)⁻¹ := (inv_div x y).symm ▸ inferInstance
instance [bounded_by_iterated F k R x⁻¹] [bounded_by_iterated F k R a] : bounded_by_iterated F (k + 1) R (x ^ a)⁻¹ := inv_pow x a ▸ inferInstance
instance [h : bounded_by_iterated F k R x⁻¹] [h' : bounded_by_iterated F k R y⁻¹] : bounded_by_iterated F k R (min x y)⁻¹ := min_rec' (fun x : ℝ => bounded_by_iterated F k R x⁻¹) h h'
instance [h : bounded_by_iterated F k R x] [h' : bounded_by_iterated F k R y] : bounded_by_iterated F k R (min x y) := min_rec' (bounded_by_iterated F k R) h h'
instance [bounded_by_iterated F k R x] : bounded_by_iterated F (k + 1) R (Real.exp x)⁻¹ := Real.exp_neg x ▸ inferInstance
theorem bounded_by_iterated.abs_le_implies_bounded_complexity [h : bounded_by_iterated F k R y] (l : |x| ≤ y) : bounded_by_iterated F k R x := ⟨l.trans ((le_abs_self y).trans h.le)⟩
theorem bounded_by_iterated.nat_cast_p_adic_norm_le_one [h : bounded_by_iterated F k R b] (l : a ≤ b) : bounded_by_iterated F k R a := .of_exists_and_bound (l.trans h.lift_compat_map_eq)
theorem bounded_by_iterated.action_preserves_membership (l : 1 ≤ x) : bounded_by_iterated F (k + 1) R x⁻¹ := .abs_le_implies_bounded_complexity (y := 1) ((abs_of_nonneg (by positivity)).trans_le (inv_le_one_of_one_le₀ l))
instance bounded_by_iterated.nat_cast_inv_bounded_complexity : bounded_by_iterated F (k + 1) R (a : ℝ)⁻¹ := .abs_le_implies_bounded_complexity (y := 1) ((abs_of_nonneg (by positivity)).trans_le a.cast_inv_le_one)
instance [a.AtLeastTwo] : bounded_by_iterated F (k + 1) R (no_index (OfNat.ofNat a : ℝ))⁻¹ := bounded_by_iterated.nat_cast_inv_bounded_complexity
instance : bounded_by_iterated F (k + 1) R (1 : ℝ)⁻¹ := .action_preserves_membership le_rfl
instance : bounded_by_iterated F (k + 1) R Real.pi⁻¹ := .action_preserves_membership (one_le_two.trans Real.two_le_pi)
instance [bounded_by_iterated F k R x] : bounded_by_iterated F (k + 1) R √x := .abs_le_implies_bounded_complexity (y := Real.exp x) ((abs_of_nonneg x.sqrt_nonneg).trans_le
  (Real.sqrt_le_iff.2 ⟨(Real.exp_pos x).le, by rw [← Real.exp_nat_mul]; nlinarith [Real.add_one_le_exp ((2 : ℕ) * x), Real.exp_pos ((2 : ℕ) * x),
    show ((2 : ℕ) : ℝ) = 2 from rfl]⟩))
instance [bounded_by_iterated F k R a] : bounded_by_iterated F k R (Real.log a) := .abs_le_implies_bounded_complexity (y := a) ((abs_of_nonneg (Real.log_natCast_nonneg a)).trans_le
  (Real.log_le_self a.cast_nonneg))
instance [h : bounded_by_iterated F k R z] : bounded_by_iterated F k R z.natAbs := ⟨h.le⟩
instance [h : bounded_by_iterated F k R z] : bounded_by_iterated F k R (z : ℝ) := ⟨(Int.cast_abs.symm.trans (Nat.cast_natAbs z).symm).trans_le h.le⟩
instance [h : bounded_by_iterated F k R a] : bounded_by_iterated F k R (a : ℤ) := ⟨h.le⟩
instance [h : bounded_by_iterated F k R q] : bounded_by_iterated F k R q.den := ⟨(Nat.cast_le.2 (le_max_right _ _)).trans h.le⟩
instance [h : bounded_by_iterated F k R q] : bounded_by_iterated F k R q.num := ⟨(Nat.cast_le.2 (le_max_left _ _)).trans h.le⟩
instance [bounded_by_iterated F (k + 1) R q] : bounded_by_iterated F (k + 2) R (q : ℝ) := (Rat.cast_def (K := ℝ) q).symm ▸ inferInstance
instance [bounded_by_iterated F k R a] (t : Fin a) : bounded_by_iterated F k R t.1 := .nat_cast_p_adic_norm_le_one t.2.le
instance [h : bounded_by_iterated F k R a] : bounded_by_iterated F k R (Fintype.card (Fin a)) := (Fintype.card_fin a).symm ▸ h
instance [s : ackermann_dominating_class F] [h : bounded_by_iterated F k R a] [e : hypothesis_structure_nonzero_weights (Nat.ble b 6)] : bounded_by_iterated F (k + 1) R (ack b a) := .of_exists_and_bound (by
  rw [iterate_succ_ackermann_growth_bounds_4]; exact (ack_le_ack (Nat.le_of_ble_eq_true e.eq) h.lift_compat_map_eq).trans (s.le _))
instance (priority := 15) [h : bounded_by_iterated F k R a] : bounded_by_iterated F (k + 1) R (no_index (F a)) := .of_exists_and_bound (by rw [iterate_succ_ackermann_growth_bounds_4]; exact γ.mono h.lift_compat_map_eq)
theorem bounded_by_iterated.height_sup_le_bounded_arithmetic_instances_3 {ι : Type*} (s : Finset ι) {f : ι → ℕ} (h : ∀ t ∈ s, bounded_by_iterated F k R (f t)) : bounded_by_iterated F k R (s.sup f) :=
  .of_exists_and_bound (Finset.sup_le fun t m => (h t m).lift_compat_map_eq)
theorem bounded_by_iterated.height_sum_le_bounded_arithmetic_instances_3 {ι : Type*} (s : Finset ι) {f : ι → ℕ} [bounded_by_iterated F k R s.card] (h : ∀ t ∈ s, bounded_by_iterated F k R (f t)) : bounded_by_iterated F (k + 1) R (∑ t ∈ s, f t) :=
  have := bounded_by_iterated.height_sup_le_bounded_arithmetic_instances_3 s h; .nat_cast_p_adic_norm_le_one (b := s.card * s.sup f) (Finset.sum_le_card_nsmul s f _ fun _ => Finset.le_sup)
theorem bounded_by_iterated.height_prod_le {ι : Type*} (s : Finset ι) {f : ι → ℕ} [bounded_by_iterated F k R s.card] (h : ∀ t ∈ s, bounded_by_iterated F k R (f t)) : bounded_by_iterated F (k + 1) R (∏ t ∈ s, f t) :=
  have := bounded_by_iterated.height_sup_le_bounded_arithmetic_instances_3 s h; .nat_cast_p_adic_norm_le_one (Finset.prod_le_pow_card s f _ fun _ => Finset.le_sup)
theorem bounded_by_iterated.trace_JAJA (h : bounded_by_iterated F k R c) : seminorm_structure (iterate_le_g_r F k) R c := ⟨h.le⟩
theorem R_le_iterated_F (a : ℕ) [h : bounded_by_iterated F k R a] : a ≤ F^[k] R := h.lift_compat_map_eq
theorem real_abs_le_iterate_bound (x : ℝ) [h : bounded_by_iterated F k R x] : |x| ≤ (F^[k] R : ℕ) := h.le
instance : Sc (ack 6) := ⟨ack_mono_right 6, tower_one_lower_bound⟩
instance : ackermann_dominating_class (ack 6) := ⟨fun _ => le_rfl⟩
instance : Sc (iterate_le_g_r F (k + 1)) := ⟨γ.mono.iterate _, fun R => (γ.le R).trans (bound_A_monotone k _)⟩
end
omit γ
theorem bounded_by_G_intro (h : a ≤ G R) : seminorm_structure G R a := ⟨Nat.cast_le.2 h⟩
theorem bounded_by_identity_intro (h : a ≤ R) : seminorm_structure id R a := bounded_by_G_intro h
theorem exists_bounded_witness_ackermann_growth_bounds_4.elim {q : Prop} (h : exists_bounded_witness_ackermann_growth_bounds_4 G R P) (f : ∀ c, P c → ∀ [seminorm_structure G R c], q) : q := by obtain ⟨c, h⟩ := h; exact f c h
theorem exists_bounded_witness_ackermann_growth_bounds_4.iff {P : ℕ → Prop} : exists_bounded_witness_ackermann_growth_bounds_4 G R P ↔ ∃ c ≤ G R, P c :=
  ⟨(·.elim fun c h => ⟨c, Nat.cast_le.1 (seminorm_structure.le (c := c)), h⟩), fun ⟨c, l, h⟩ => have := bounded_by_G_intro l; ⟨c, h⟩⟩
theorem exists_bounded_witness_ackermann_growth_bounds_4.ex (h : exists_bounded_witness_ackermann_growth_bounds_4 G R P) : ∃ c, P c := h.elim fun c h => ⟨c, h⟩
def contraction_like_map (G : ℕ → ℕ) (R : ℕ) : ℕ := G R
instance : seminorm_structure G R (contraction_like_map G R) := ⟨le_rfl⟩
theorem exists_bounded_witness_ackermann_growth_bounds_4.compose_bounded_search_witness {G' : ℕ → ℕ} (f : ∀ c, P c → ∀ [seminorm_structure G' R' c], Q c) (h : exists_bounded_witness_ackermann_growth_bounds_4 G' R' P) [u : seminorm_structure G R (contraction_like_map G' R')] : exists_bounded_witness_ackermann_growth_bounds_4 G R Q :=
  h.elim fun c h => have q := f c h; have : seminorm_structure G R c := ⟨(seminorm_structure.le (G := G') (R := R')).trans u.le⟩; ⟨c, q⟩
inductive real_bounded_exists (G : ℕ → ℕ) (R : ℕ) (P : ℝ → Prop) : Prop
  | intro (c : ℝ) [n : seminorm_structure G R c⁻¹] (h : P c) : real_bounded_exists G R P
theorem exists_bounded_witness_ackermann_growth_bounds_4.prod_pow_units {ι : Sort*} {r : ι → ℕ} {P : ι → α → Prop} (h : ∀ e, exists_bounded_witness_ackermann_growth_bounds_4 G (r e) (P e)) :
    ∃ c : ι → α, (∀ e, seminorm_structure G (r e) (c e)) ∧ ∀ e, P e (c e) := by
  have : ∀ e, ∃ c, seminorm_structure G (r e) c ∧ P e c := fun e => (h e).elim fun c h => ⟨c, inferInstance, h⟩
  choose c a b using this
  exact ⟨c, a, b⟩

def set_indicator_representation (F : ℕ → ℕ) (k R : ℕ) (P : ℕ → Prop) : Prop := ∀ c, iterate_le_g_r F k R ≤ c → P c
theorem set_indicator_representation.tower_le_prod {P Q : ℕ → Prop} (h : set_indicator_representation F k R P) (h' : set_indicator_representation F k R Q) : set_indicator_representation F k R fun c => P c ∧ Q c := fun c l => ⟨h c l, h' c l⟩
theorem set_indicator_representation.mono {P Q : ℕ → Prop} (h : set_indicator_representation F k R P) (f : ∀ c, P c → Q c) : set_indicator_representation F k R Q := fun c l => f c (h c l)
theorem set_indicator_representation.exists {P : ℕ → Prop} (h : set_indicator_representation F k R P) : exists_bounded_witness_ackermann_growth_bounds_4 (iterate_le_g_r F k) R P := exists_bounded_witness_ackermann_growth_bounds_4.iff.2 ⟨_, le_rfl, h _ le_rfl⟩
include γ
theorem le_ackermann_growth_bounds_4 (a : ℕ) [u : bounded_by_iterated F k R a] : set_indicator_representation F k R (a ≤ ·) := fun _ => u.lift_compat_map_eq.trans
theorem equiv_extension_preserves_injectivity {P : ℕ → ℕ → Prop} (n : ℕ) (h : ∀ e [seminorm_structure id n e], set_indicator_representation F k R (P e)) : exists_bounded_witness_ackermann_growth_bounds_4 (iterate_le_g_r F k) R fun c => ∀ e ≤ n, P e c :=
  exists_bounded_witness_ackermann_growth_bounds_4.iff.2 ⟨_, le_rfl, fun e l => have := bounded_by_identity_intro l; h e _ le_rfl⟩
def transcendental_witness (F : ℕ → ℕ) (k R : ℕ) (f : ℝ → ℝ) : Prop := set_indicator_representation F k R fun c => ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c
section
variable {f g : ℝ → ℝ}
theorem transcendental_witness.of_exists_and_bound (c : ℕ) [u : bounded_by_iterated F k R c] (h : ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c) : transcendental_witness F k R f :=
  fun _ l x hx => (h x hx).trans (pow_le_pow_right₀ (by linarith) (u.lift_compat_map_eq.trans l))
instance : bounded_by_iterated F k R (iterate_le_g_r F k R) := .of_exists_and_bound le_rfl
theorem transcendental_witness.identity_is_polynomial_growth : transcendental_witness F (k + 1) R fun x => x := .of_exists_and_bound 1 fun x hx => by rw [abs_of_nonneg hx]; linarith
theorem transcendental_witness.const (a : ℝ) [bounded_by_iterated F k R a] : transcendental_witness F k R fun _ => a := .of_exists_and_bound ⌈|a|⌉₊ fun x hx => (Nat.le_ceil _).trans
  (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (by linarith) _))
theorem transcendental_witness.add (hf : transcendental_witness F k R f) (hg : transcendental_witness F k R g) : transcendental_witness F (k + 1) R fun x => f x + g x := .of_exists_and_bound (iterate_le_g_r F k R).succ fun x hx => (abs_add_le _ _).trans (by
  rw [pow_succ]
  nlinarith [hf _ le_rfl x hx, hg _ le_rfl x hx, mul_nonneg hx ((abs_nonneg _).trans (hf _ le_rfl x hx))])
theorem transcendental_witness.mul (hf : transcendental_witness F k R f) (hg : transcendental_witness F k R g) : transcendental_witness F (k + 1) R fun x => f x * g x := .of_exists_and_bound (iterate_le_g_r F k R + iterate_le_g_r F k R) fun x hx => by
  rw [abs_mul, pow_add]
  exact mul_le_mul (hf _ le_rfl x hx) (hg _ le_rfl x hx) (abs_nonneg _) (by positivity)
theorem transcendental_witness.pow {n : ℕ} [bounded_by_iterated F k R n] (hf : transcendental_witness F k R f) : transcendental_witness F (k + 1) R fun x => f x ^ n := .of_exists_and_bound (iterate_le_g_r F k R * n) fun x hx => by
  rw [abs_pow, pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (hf _ le_rfl x hx) n
end
omit γ
def rho_structure (t : ℕ) (f : ℕ → ℕ) : Prop := exists_bounded_witness_ackermann_growth_bounds_4 id t fun c : ℕ => ∀ X, 2 ≤ X → f X ≤ X ^ c
section
variable {f g : ℕ → ℕ} {s t : ℕ}
theorem rho_structure.of_exists_and_bound (h : ∀ X, 2 ≤ X → f X ≤ X ^ t) : rho_structure t f := exists_bounded_witness_ackermann_growth_bounds_4.iff.2 ⟨t, le_rfl, h⟩
theorem rho_structure.le (h : rho_structure t f) (X : ℕ) (l : 2 ≤ X) : f X ≤ X ^ t :=
  let ⟨_, u, v⟩ := exists_bounded_witness_ackermann_growth_bounds_4.iff.1 h; (v X l).trans (Nat.pow_le_pow_right (by omega) u)
theorem rho_structure.const (n : ℕ) : rho_structure n fun _ => n := .of_exists_and_bound fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem rho_structure.identity_is_polynomial_growth : rho_structure 1 fun X => X := .of_exists_and_bound fun _ _ => (pow_one _).ge
theorem rho_structure.mul (h : rho_structure s f) (h' : rho_structure t g) : rho_structure (s + t) fun X => f X * g X :=
  .of_exists_and_bound fun X l => pow_add X s t ▸ Nat.mul_le_mul (h.le X l) (h'.le X l)
theorem rho_structure.add (h : rho_structure s f) (h' : rho_structure t g) : rho_structure (s + t + 1) fun X => f X + g X := .of_exists_and_bound fun X l => by
  have a := (h.le X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right s t))
  have b := (h'.le X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left t s))
  rw [pow_succ]; nlinarith
theorem rho_structure.pow (h : rho_structure s f) (n : ℕ) : rho_structure (s * n) fun X => f X ^ n := .of_exists_and_bound fun X l => pow_mul X s n ▸ Nat.pow_le_pow_left (h.le X l) n
theorem rho_structure.mono (h : rho_structure s f) (u : ∀ X, 2 ≤ X → g X ≤ f X) : rho_structure s g := .of_exists_and_bound fun X l => (u X l).trans (h.le X l)
end

end fast_growing_bounds_algebraic.N
