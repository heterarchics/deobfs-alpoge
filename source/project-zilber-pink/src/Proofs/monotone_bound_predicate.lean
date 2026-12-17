import Mathlib

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace fast_growing_bounds_algebraic.Y
open Finset

class Sc where
  F : ℕ → ℕ
  mono : Monotone F
  le : ∀ R, ack 6 R ≤ F R
def integral_matrix [Sc] (k R : ℕ) : ℕ := Sc.F^[k] R
structure bound_predicate where
  p : ℕ → Prop
  mono : ∀ {R R'}, p R → R ≤ R' → p R'
class has_bound_predicate (α : Type*) where
  theta_function_properties_trace_identities_and_valuation_bounds : α → bound_predicate
def theta_function_properties_trace_identities_and_valuation_bounds {α : Type*} [has_bound_predicate α] (x : α) : bound_predicate := has_bound_predicate.theta_function_properties_trace_identities_and_valuation_bounds x
def bound_predicate.tower_le_prod (S T : bound_predicate) : bound_predicate := ⟨fun R => S.p R ∧ T.p R, fun h l => ⟨S.mono h.1 l, T.mono h.2 l⟩⟩
def bound_predicate.top : bound_predicate := ⟨fun _ => True, fun _ _ => trivial⟩
def bound_predicate.all {ι : Sort*} (T : ι → bound_predicate) : bound_predicate := ⟨fun R => ∀ i, (T i).p R, fun h l i => (T i).mono (h i) l⟩
def bound_predicate.of_exists_and_bound (p : ℕ → Prop) : bound_predicate := ⟨fun R => ∃ R' ≤ R, p R', fun ⟨r, a, b⟩ l => ⟨r, a.trans l, b⟩⟩
class monotone_predicate_le (S T : bound_predicate) : Prop where
  le : ∀ R, S.p R → T.p R
class bool_eq (a b : Bool) : Prop where
  eq : a = b
instance (a : Bool) : bool_eq a a := ⟨rfl⟩
class Le (j k : ℕ) : Prop where
  le : j ≤ k
class auto_prop (j : ℕ) : Prop
instance (priority := 10) (j : ℕ) : auto_prop j := ⟨⟩
instance (i j : ℕ) [auto_prop i] [auto_prop j] : auto_prop (Nat.add i j) := ⟨⟩
instance {j k : ℕ} [auto_prop j] [auto_prop k] [h : bool_eq (Nat.ble j k) true] : Le j k := ⟨Nat.le_of_ble_eq_true h.eq⟩
class nat_le_mul_class (j m : ℕ) : Prop where
  le : j ≤ m
class nat_le_mul_bound (j m : ℕ) (n : outParam ℕ) : Prop where
  le : j ≤ n * m
section
variable {i j k m n c d : ℕ}
instance [auto_prop j] : auto_prop (Nat.mul n j) := ⟨⟩
instance : nat_le_mul_class j j := ⟨le_rfl⟩
instance [h : bool_eq (Nat.ble j m) true] : nat_le_mul_class j m := ⟨Nat.le_of_ble_eq_true h.eq⟩
instance [h : nat_le_mul_class j m] : nat_le_mul_class j (Nat.add m i) := ⟨h.le.trans (m.le_add_right i)⟩
instance [h : nat_le_mul_class j m] : nat_le_mul_class j (Nat.add i m) := ⟨h.le.trans (m.le_add_left i)⟩
instance [x : nat_le_mul_bound i m c] [y : nat_le_mul_bound j m d] : nat_le_mul_bound (Nat.add i j) m (Nat.add c d) := ⟨(Nat.add_le_add x.le y.le).trans (Nat.add_mul c d m).ge⟩
instance [x : nat_le_mul_bound j m c] : nat_le_mul_bound (Nat.mul n j) m (Nat.mul n c) := ⟨(Nat.mul_le_mul_left n x.le).trans (Nat.mul_assoc n c m).ge⟩
instance [h : nat_le_mul_class j m] : nat_le_mul_bound j m 1 := ⟨h.le.trans (one_mul m).ge⟩
instance (priority := 10) [auto_prop j] [x : nat_le_mul_bound j m c] [h : bool_eq (Nat.ble c n) true] : Le j (Nat.mul n m) :=
  ⟨x.le.trans (Nat.mul_le_mul_right m (Nat.le_of_ble_eq_true h.eq))⟩
end
abbrev tower_10_pow_100 (h : ℕ) : ℕ := Nat.pow (Nat.pow 10 100) h
instance monotone_predicate_le.self {S : bound_predicate} : monotone_predicate_le S S := ⟨fun _ => id⟩
instance monotone_predicate_le.prod_fst_x {S T U : bound_predicate} [x : monotone_predicate_le S T] : monotone_predicate_le (S.tower_le_prod U) T := ⟨fun R s => x.le R s.1⟩
instance monotone_predicate_le.snd {S T U : bound_predicate} [x : monotone_predicate_le S T] : monotone_predicate_le (U.tower_le_prod S) T := ⟨fun R s => x.le R s.2⟩
section
variable [Sc]
class shift_le_x (S T : bound_predicate) (k : ℕ) : Prop where
  le : ∀ R, S.p R → T.p (integral_matrix k R)
class shift_le_out (S T : bound_predicate) (k : outParam ℕ) : Prop where
  le : ∀ R, S.p R → T.p (integral_matrix k R)
inductive root_system_parameters {β : Type*} (S : bound_predicate) (k : ℕ) (F : β → bound_predicate) (P : β → Prop) : Prop
  | intro (c : β) [b : shift_le_x S (F c) k] (h : P c)

variable {S T U V : bound_predicate} {i j k a b R R' : ℕ} {α β : Type*}
theorem shift_add_growth_bound_predicates (i j R : ℕ) : integral_matrix (i + j) R = integral_matrix i (integral_matrix j R) := Function.iterate_add_apply _ _ _ _
theorem bound_A_monotone (k R : ℕ) : R ≤ integral_matrix k R := Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le.trans (Sc.le n)) k R
theorem tower_index_monotone (h : j ≤ k) (h' : R ≤ R') : integral_matrix j R ≤ integral_matrix k R' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact (Sc.mono.iterate j h').trans (shift_add_growth_bound_predicates d j R' ▸ bound_A_monotone d _)
theorem tower_one_lower_bound (M : ℕ) : (M + 2) ^ (M + 2) ≤ integral_matrix 1 M ∧ 250 ≤ integral_matrix 1 M := by
  have h : _ < ack 6 M := (ack_ack_lt_ack_max_add_two 3 3 M).trans_le (ack_mono_left M (show max 3 3 + 2 ≤ 6 by decide))
  have e : 8 ≤ 2 ^ (M + 3) := Nat.pow_le_pow_right two_pos (show 3 ≤ M + 3 by omega)
  have s : ∀ n, (n + 2) * (n + 2) + 1 ≤ 2 ^ (n + 3) := fun n => by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; nlinarith
  rw [ack_three, ack_three, Nat.sub_add_cancel (by omega)] at h
  have u := Nat.pow_le_pow_right two_pos (s M)
  have v := Nat.pow_le_pow_right two_pos e
  have w := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := M + 2)).le (M + 2)
  rw [← pow_mul] at w
  rw [pow_succ] at u
  exact ⟨le_trans (by omega) (Sc.le M), le_trans (by omega) (Sc.le M)⟩
theorem shift_le_out.tower_step_of_pointwise (h : ∀ R, T.p R → U.p R) [x : shift_le_out S T i] : shift_le_out S U i := ⟨fun R s => h _ (x.le R s)⟩
theorem shift_le_out.up (h : ∀ R, T.p R → U.p ((R + 2) ^ (R + 2))) [x : shift_le_out S T i] : shift_le_out S U (Nat.add 1 i) :=
  ⟨fun R s => U.mono (h _ (x.le R s)) ((tower_one_lower_bound _).1.trans_eq (shift_add_growth_bound_predicates 1 i R).symm)⟩
instance (priority := 50) shift_le_x.of_exists_and_bound [bool_eq (Nat.ble k k) true] [x : shift_le_out S T j] [Le j k] : shift_le_x S T k := ⟨fun R s => T.mono (x.le R s) (tower_index_monotone Le.le le_rfl)⟩
instance (priority := 100) shift_le_out.le_of_le_R [x : shift_le_x U T i] [y : shift_le_out S U j] : shift_le_out S T (Nat.add i j) :=
  ⟨fun R s => T.mono (x.le _ (y.le R s)) (shift_add_growth_bound_predicates i j R).ge⟩
instance (priority := 2000) shift_le_out.self [x : monotone_predicate_le S T] : shift_le_out S T 0 := ⟨x.le⟩
instance shift_le_out.top : shift_le_out S .top 0 := ⟨fun _ _ => trivial⟩
instance shift_le_out.tower_le_prod [x : shift_le_out S T i] [y : shift_le_out S U j] : shift_le_out S (T.tower_le_prod U) (Nat.add i j) :=
  ⟨fun R s => ⟨T.mono (x.le R s) (tower_index_monotone (i.le_add_right j) le_rfl), U.mono (y.le R s) (tower_index_monotone (j.le_add_left i) le_rfl)⟩⟩
theorem shift_le_out.tower_step_of_pair (h : ∀ R, T.p R → U.p R → V.p ((R + 2) ^ (R + 2))) [shift_le_out S T i] [shift_le_out S U j] : shift_le_out S V (Nat.add 1 (Nat.add i j)) :=
  .up (T := T.tower_le_prod U) fun R s => h R s.1 s.2
theorem shift_le_x.mono (x : shift_le_x S T j) (h : j ≤ k) : shift_le_x S T k := ⟨fun R s => T.mono (x.le R s) (tower_index_monotone h le_rfl)⟩
instance (priority := 40) shift_le_x.projection_2 [bool_eq (Nat.ble a a) true] [x : shift_le_out S T j] [Le j (Nat.mul a k)] : shift_le_x S T (Nat.mul a k) :=
  shift_le_x.mono ⟨x.le⟩ Le.le
class Ext (S U T V : bound_predicate) : Prop where
  extract_witness_from_existential_bounded_field_degree_framework : ∀ {i}, shift_le_out S U i → shift_le_out T V i
instance : Ext S U S U := ⟨id⟩
instance {W : bound_predicate} [e : Ext S U T V] : Ext S U (W.tower_le_prod T) (W.tower_le_prod V) := ⟨fun x => ⟨fun R s => ⟨W.mono s.1 (bound_A_monotone _ R), (e.extract_witness_from_existential_bounded_field_degree_framework x).le R s.2⟩⟩⟩

namespace root_system_parameters
variable {F : β → bound_predicate} {P Q : β → Prop}
theorem ex (h : root_system_parameters S k F P) : ∃ c, shift_le_x S (F c) k ∧ P c := by obtain ⟨c, h⟩ := h; exact ⟨c, inferInstance, h⟩
theorem exists_witness_bounded_search_witness (h : root_system_parameters S k F P) : ∃ c, P c := h.ex.imp fun _ => And.right
theorem elim {q : Prop} (h : root_system_parameters S k F P) (f : ∀ c, P c → [shift_le_x S (F c) k] → q) : q := by obtain ⟨c, h⟩ := h; exact f c h
theorem compose_bounded_search_witness (h : root_system_parameters T i F P) (f : ∀ c, P c → Q c) [shift_le_out S T j] [Le (Nat.add i j) k] : root_system_parameters S k F Q := by
  obtain ⟨c, h⟩ := h; exact .intro c (b := shift_le_x.mono ⟨(shift_le_out.le_of_le_R (U := T) (i := i)).le⟩ Le.le) (f c h)
theorem up (h : root_system_parameters S j F P) [Le j k] : root_system_parameters S k F P := by
  obtain ⟨c, h⟩ := h; exact .intro c (b := shift_le_x.mono (j := j) inferInstance Le.le) h
theorem lift (h : root_system_parameters V j F P) (x : shift_le_out S U i) [e : Ext S U T V] [Le (Nat.add j i) k] : root_system_parameters T k F P := have := e.extract_witness_from_existential_bounded_field_degree_framework x; h.compose_bounded_search_witness fun _ h => h
theorem imp' (h : root_system_parameters S k F P) (f : ∀ c, P c → [shift_le_x S (F c) k] → Q c) : root_system_parameters S k F Q := by obtain ⟨c, h⟩ := h; exact ⟨c, f c h⟩
def choose (h : root_system_parameters S k F P) : β := h.ex.choose
theorem choose_spec_2 (h : root_system_parameters S k F P) : P h.choose := h.ex.choose_spec.2
instance (h : root_system_parameters T i F P) : shift_le_x T (F h.choose) i := h.ex.choose_spec.1
theorem of_exists_and_bound (o : ∃ c, P c) (h : ∀ R, S.p R → ∃ c, (F c).p (integral_matrix k R) ∧ P c) : root_system_parameters S k F P := by
  classical
  by_cases e : ∃ R, S.p R
  · obtain ⟨c, b, h⟩ := h _ (Nat.find_spec e)
    exact .intro c (b := ⟨fun R s => (F c).mono b (tower_index_monotone le_rfl (Nat.find_min' e s))⟩) h
  · exact o.elim fun c h => .intro c (b := ⟨fun R s => (e ⟨R, s⟩).elim⟩) h
theorem bound_witness (h : root_system_parameters S k F P) (s : S.p R) : ∃ c, (F c).p (integral_matrix k R) ∧ P c := h.ex.imp fun _ h => ⟨h.1.le R s, h.2⟩
end root_system_parameters
end

variable {S T U V : bound_predicate} {i j k a b R R' : ℕ} {α β : Type*}
instance : has_bound_predicate ℕ := ⟨fun a => ⟨(a ≤ ·), le_trans⟩⟩
instance : has_bound_predicate ℤ := ⟨fun a => theta_function_properties_trace_identities_and_valuation_bounds a.natAbs⟩
instance : has_bound_predicate ℚ := ⟨fun a => (theta_function_properties_trace_identities_and_valuation_bounds a.num).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds a.den)⟩
instance : has_bound_predicate ℝ := ⟨fun x => ⟨fun R => |x| ≤ R, fun h l => h.trans (Nat.cast_le.2 l)⟩⟩
instance (n : ℕ) : has_bound_predicate (Fin n) := ⟨fun _ => .top⟩
instance [has_bound_predicate β] : has_bound_predicate (α → β) := ⟨fun f => .all fun i => theta_function_properties_trace_identities_and_valuation_bounds (f i)⟩
instance {α' : Type*} [has_bound_predicate β] : has_bound_predicate (Matrix α α' β) := ⟨fun f => .all fun i => .all fun j => theta_function_properties_trace_identities_and_valuation_bounds (f i j)⟩
instance [has_bound_predicate α] [has_bound_predicate β] : has_bound_predicate (α × β) := ⟨fun x => (theta_function_properties_trace_identities_and_valuation_bounds x.1).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds x.2)⟩
instance [has_bound_predicate α] : has_bound_predicate (Finset α) := ⟨fun s => (theta_function_properties_trace_identities_and_valuation_bounds s.card).tower_le_prod (.all fun x : s => theta_function_properties_trace_identities_and_valuation_bounds x.1)⟩
def covering_condition_weight_decomposition_proximity (x : ℝ) : bound_predicate := theta_function_properties_trace_identities_and_valuation_bounds x⁻¹
theorem nat_poly_bound_growth_bound_predicates (R : ℕ) : R + R ≤ (R + 2) ^ (R + 2) ∧ R * R ≤ (R + 2) ^ (R + 2) ∧ R + 1 ≤ (R + 2) ^ (R + 2) := by
  have := Nat.pow_le_pow_right (show 0 < R + 2 by omega) (show 2 ≤ R + 2 by omega)
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
theorem pow_le_pow_bound (h : a ≤ R + 2) (h' : b ≤ R) : a ^ b ≤ (R + 2) ^ (R + 2) :=
  (Nat.pow_le_pow_left h b).trans (Nat.pow_le_pow_right (by omega) (by omega))
def compatible_family_truncated_gauge_approximation (s : Finset α) (f : α → ℕ) : bound_predicate := (theta_function_properties_trace_identities_and_valuation_bounds s.card).tower_le_prod (.all fun x : s => theta_function_properties_trace_identities_and_valuation_bounds (f x))
variable [Sc]
namespace shift_le_out
instance (priority := 1500) self_2 [h : bool_eq (Nat.ble a (Nat.pow 2 250)) true] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds a) 2 := ⟨fun R _ => show a ≤ _ from
  ((Nat.le_of_ble_eq_true h.eq).trans (pow_le_pow_bound (a := 2) (by omega) (tower_one_lower_bound R).2)).trans ((tower_one_lower_bound _).1.trans_eq (shift_add_growth_bound_predicates 1 1 R).symm)⟩
section
variable [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds a) i]
instance bounded_succ_instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds a.succ) (Nat.add 1 i) := up (T := theta_function_properties_trace_identities_and_valuation_bounds a) fun R h => (Nat.succ_le_succ h).trans (nat_poly_bound_growth_bound_predicates R).2.2
instance sub_2 : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (a - b)) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds a) fun _ h => (Nat.sub_le a b).trans h
instance bounded_div_instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (a / b)) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds a) fun _ h => (Nat.div_le_self a b).trans h
instance bounded_factorial_instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds a.factorial) (Nat.add 1 i) := up (T := theta_function_properties_trace_identities_and_valuation_bounds a) fun _ h => (Nat.factorial_le_pow a).trans (pow_le_pow_bound (le_add_right h) h)
instance bounded_choose_instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (a.choose b)) (Nat.add 1 i) := up (T := theta_function_properties_trace_identities_and_valuation_bounds a) fun _ h => (Nat.choose_le_two_pow a b).trans (pow_le_pow_bound (by omega) h)
instance bounded_range_instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (range a)) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds a) fun _ h => ⟨(card_range a).trans_le h, fun x => (mem_range.1 x.2).le.trans h⟩
instance bounded_fintype_card_fin_instance : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card (Fin a))) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds a) fun _ h => (Fintype.card_fin a).trans_le h
instance integer_cast_bound_at_level : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (a : ℤ)) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds a) fun _ h => h
instance real_cast_bound_at_level : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (a : ℝ)) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds a) fun _ h => (Nat.abs_cast a).trans_le (Nat.cast_le.2 h)
instance nat_literal_bound [a.AtLeastTwo] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (no_index (OfNat.ofNat a : ℝ))) i := real_cast_bound_at_level
variable [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds b) j]
instance add : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (a + b)) (Nat.add 1 (Nat.add i j)) := tower_step_of_pair (T := theta_function_properties_trace_identities_and_valuation_bounds a) (U := theta_function_properties_trace_identities_and_valuation_bounds b) fun R h h' => (Nat.add_le_add h h').trans (nat_poly_bound_growth_bound_predicates R).1
instance mul : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (a * b)) (Nat.add 1 (Nat.add i j)) := tower_step_of_pair (T := theta_function_properties_trace_identities_and_valuation_bounds a) (U := theta_function_properties_trace_identities_and_valuation_bounds b) fun R h h' => (Nat.mul_le_mul h h').trans (nat_poly_bound_growth_bound_predicates R).2.1
instance pow : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (a ^ b)) (Nat.add 1 (Nat.add i j)) := tower_step_of_pair (T := theta_function_properties_trace_identities_and_valuation_bounds a) (U := theta_function_properties_trace_identities_and_valuation_bounds b) fun _ h => pow_le_pow_bound (le_add_right h)
instance max_bound_bounded_arithmetic_instances_3_2 : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (max a b)) (Nat.add i j) := tower_step_of_pointwise (T := (theta_function_properties_trace_identities_and_valuation_bounds a).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds b)) fun _ h => max_le h.1 h.2
instance lcm_bound : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (a.lcm b)) (Nat.add 1 (Nat.add i j)) := bounded_div_instance
instance ite_bound {c : Prop} [Decidable c] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (if c then a else b)) (Nat.add i j) :=
  tower_step_of_pointwise (T := (theta_function_properties_trace_identities_and_valuation_bounds a).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds b)) fun _ h => by split_ifs; exacts [h.1, h.2]
end
instance int_nat_abs_bound {z : ℤ} [x : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds z) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds z.natAbs) i := x
instance int_to_nat_bound {z : ℤ} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds z) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds z.toNat) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds z) fun R (h : z.natAbs ≤ R) => show z.toNat ≤ R by omega
instance neg_z_bound {z : ℤ} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds z) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (-z)) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds z) fun _ h => z.natAbs_neg.trans_le h
instance abs_z_bound {z : ℤ} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds z) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds |z|) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds z) fun _ h => z.natAbs_abs.trans_le h
instance add_bound_bounded_arithmetic_instances_2 {z w : ℤ} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (z.natAbs + w.natAbs)) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (z + w)) i :=
  tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds (z.natAbs + w.natAbs)) fun _ h => (z.natAbs_add_le w).trans h
instance mul_bound_bounded_arithmetic_instances_2 {z w : ℤ} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (z.natAbs * w.natAbs)) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (z * w)) i :=
  tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds (z.natAbs * w.natAbs)) fun _ h => (z.natAbs_mul w).trans_le h
instance pow_bound_bounded_arithmetic_instances_2 {z : ℤ} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (z.natAbs ^ a)) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (z ^ a)) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds (z.natAbs ^ a)) fun _ h => (z.natAbs_pow a).trans_le h
instance det {M : Matrix (Fin a) (Fin a) ℤ} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds a) i] [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds M) j] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds M.det) (Nat.add 1 (Nat.add 1 (Nat.add i j))) :=
  have : shift_le_out S ⟨fun R => M.det.natAbs ≤ R * R, fun h l => h.trans (Nat.mul_le_mul l l)⟩ (Nat.add 1 (Nat.add i j)) :=
    tower_step_of_pair (T := theta_function_properties_trace_identities_and_valuation_bounds a) (U := theta_function_properties_trace_identities_and_valuation_bounds M) fun R h h' => by
      have := Matrix.det_le (A := M) (abv := .abs) (x := R) fun x y => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h' x y))
      rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, ← Int.natCast_natAbs] at this
      exact le_trans (by exact_mod_cast this) (Nat.mul_le_mul ((Nat.factorial_le_pow a).trans (pow_le_pow_bound (le_add_right h) h))
        (pow_le_pow_bound (a := R) (by omega) h))
  up (x := this) fun R h => le_trans h (nat_poly_bound_growth_bound_predicates R).2.1
instance den {q : ℚ} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds q) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds q.den) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds q) fun _ h => h.2
instance rational_num_bound {q : ℚ} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds q) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds q.num) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds q) fun _ h => h.1
instance card [has_bound_predicate α] {s : Finset α} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds s) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds s.card) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds s) fun _ h => h.1
instance (priority := 60) primrec_fst_of_tuple [has_bound_predicate β] {f : α → β} {x : α} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds f) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (f x)) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds f) fun _ h => h x
instance (priority := 60) inst_shift_le_out {α' : Type*} [has_bound_predicate β] {f : Matrix α α' β} {x y} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds f) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (f x y)) i :=
  tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds f) fun _ h => h x y
instance pair_height_add [has_bound_predicate α] [has_bound_predicate β] {x : α} {y : β} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds x) i] [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds y) j] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (x, y)) (Nat.add i j) := shift_le_out.tower_le_prod
instance prod_fst_x [has_bound_predicate α] [has_bound_predicate β] {x : α × β} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds x) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds x.1) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds x) fun _ h => h.1
instance snd [has_bound_predicate α] [has_bound_predicate β] {x : α × β} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds x) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds x.2) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds x) fun _ h => h.2
variable {s : Finset α} {f : α → ℕ}
instance height_bind_le [has_bound_predicate α] [x : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds s) i] [y : ∀ z, shift_le_out (S.tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds z)) (theta_function_properties_trace_identities_and_valuation_bounds (f z)) j] : shift_le_out S (compatible_family_truncated_gauge_approximation s f) (Nat.add j i) := ⟨fun R h =>
  ⟨(x.le R h).1.trans (tower_index_monotone (i.le_add_left j) le_rfl), fun z => ((y z).le _ ⟨S.mono h (bound_A_monotone i R), (x.le R h).2 z⟩).trans (shift_add_growth_bound_predicates j i R).ge⟩⟩
instance height_fintype_bind_le [Fintype α] [x : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (Fintype.card α)) i] [y : ∀ z, shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (f z)) j] : shift_le_out S (compatible_family_truncated_gauge_approximation s f) (Nat.add j i) := ⟨fun R h =>
  ⟨(card_le_univ s).trans ((x.le R h).trans (tower_index_monotone (i.le_add_left j) le_rfl)), fun z => ((y z).le R h).trans
    (tower_index_monotone (j.le_add_right i) le_rfl)⟩⟩
section
variable [shift_le_out S (compatible_family_truncated_gauge_approximation s f) i]
instance height_sum_le_bounded_arithmetic_instances_3 : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (∑ x ∈ s, f x)) (Nat.add 1 i) := up (T := compatible_family_truncated_gauge_approximation s f) fun R h =>
  (sum_le_card_nsmul s f R fun x m => h.2 ⟨x, m⟩).trans ((Nat.mul_le_mul_right R h.1).trans (nat_poly_bound_growth_bound_predicates R).2.1)
instance height_prod_le : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (∏ x ∈ s, f x)) (Nat.add 1 i) := up (T := compatible_family_truncated_gauge_approximation s f) fun R h =>
  (prod_le_pow_card s f R fun x m => h.2 ⟨x, m⟩).trans (pow_le_pow_bound (by omega) h.1)
omit [shift_le_out S (compatible_family_truncated_gauge_approximation s f) i] in
instance sum_bound_bounded_arithmetic_instances_2 {g : α → ℤ} [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (∑ x ∈ s, (g x).natAbs)) j] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (∑ x ∈ s, g x)) j :=
  tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds (∑ x ∈ s, (g x).natAbs)) fun _ h => (Int.natAbs_sum_le s g).trans h
instance height_sup_le_bounded_arithmetic_instances_3 : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (s.sup f)) i := tower_step_of_pointwise (T := compatible_family_truncated_gauge_approximation s f) fun _ h => Finset.sup_le fun x m => h.2 ⟨x, m⟩
end
variable {x y : ℝ}
instance height_zero_real : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (0 : ℝ)) 0 := ⟨fun R _ => abs_zero.trans_le (Nat.cast_nonneg _)⟩
instance height_one_real : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (1 : ℝ)) 2 := Nat.cast_one (R := ℝ) ▸ real_cast_bound_at_level
instance height_inv_le [h : shift_le_out S (covering_condition_weight_decomposition_proximity x) i] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds x⁻¹) i := h
instance height_inv_real_le_two : shift_le_out S (covering_condition_weight_decomposition_proximity (a : ℝ)) 2 := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds (1 : ℝ)) fun _ h => le_trans (by
  rw [abs_one, abs_inv, Nat.abs_cast]; exact Nat.cast_inv_le_one a) h
instance height_of_nat_inv_le_two [a.AtLeastTwo] : shift_le_out S (covering_condition_weight_decomposition_proximity (no_index (OfNat.ofNat a))) 2 := height_inv_real_le_two
instance height_one_inv_le_two : shift_le_out S (covering_condition_weight_decomposition_proximity 1) 2 := Nat.cast_one (R := ℝ) ▸ height_inv_real_le_two
section
variable [h : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds x) i]
instance height_inv_inv_le : shift_le_out S (covering_condition_weight_decomposition_proximity x⁻¹) i := (congrArg (shift_le_out S · i) (congrArg theta_function_properties_trace_identities_and_valuation_bounds (inv_inv x))).mpr h
instance height_neg_le_bounded_arithmetic_instances_3 : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (-x)) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds x) fun _ h => (abs_neg x).trans_le h
instance abs_bound_bounded_arithmetic_instances_3 : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds |x|) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds x) fun _ h => (abs_abs x).trans_le h
instance nat_ceil_bound_bounded_arithmetic_instances_3 : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds ⌈x⌉₊) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds x) fun _ h => Nat.ceil_le.2 ((le_abs_self x).trans h)
instance nat_floor_bound : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds ⌊x⌋₊) i := tower_step_of_pointwise (T := theta_function_properties_trace_identities_and_valuation_bounds ⌈x⌉₊) fun _ h => (Nat.floor_le_ceil x).trans h
instance pow_bound_bounded_arithmetic_instances_3_3 [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds b) j] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (x ^ b)) (Nat.add 1 (Nat.add i j)) := tower_step_of_pair (T := theta_function_properties_trace_identities_and_valuation_bounds x) (U := theta_function_properties_trace_identities_and_valuation_bounds b) fun R h h' =>
  (abs_pow x b).trans_le ((pow_le_pow_left₀ (abs_nonneg x) h b).trans (by exact_mod_cast pow_le_pow_bound (by omega) h'))
instance exp : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (Real.exp x)) (Nat.add 1 i) := up (T := theta_function_properties_trace_identities_and_valuation_bounds x) fun R h => (Real.abs_exp x).trans_le
  ((Real.exp_le_exp.2 ((le_abs_self x).trans h)).trans (by
    rw [← Real.exp_one_pow]
    refine (pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ))) R).trans ?_
    obtain rfl | r := R.eq_zero_or_pos
    · norm_num
    · exact_mod_cast pow_le_pow_bound (by omega) le_rfl))
instance exp_neg_bound_bounded_arithmetic_instances_3 : shift_le_out S (covering_condition_weight_decomposition_proximity (Real.exp x)) (Nat.add 1 i) := (congrArg (shift_le_out S · _) (congrArg theta_function_properties_trace_identities_and_valuation_bounds (Real.exp_neg x))).mp exp
variable [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds y) j]
instance add_bound_bounded_arithmetic_instances_3_3 : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (x + y)) (Nat.add 1 (Nat.add i j)) := tower_step_of_pair (T := theta_function_properties_trace_identities_and_valuation_bounds x) (U := theta_function_properties_trace_identities_and_valuation_bounds y) fun R h h' =>
  (abs_add_le x y).trans ((add_le_add h h').trans (by exact_mod_cast (nat_poly_bound_growth_bound_predicates R).1))
instance mul_bound_bounded_arithmetic_instances_3_3 : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (x * y)) (Nat.add 1 (Nat.add i j)) := tower_step_of_pair (T := theta_function_properties_trace_identities_and_valuation_bounds x) (U := theta_function_properties_trace_identities_and_valuation_bounds y) fun R h h' =>
  (abs_mul x y).trans_le ((mul_le_mul h h' (abs_nonneg y) R.cast_nonneg).trans (by exact_mod_cast (nat_poly_bound_growth_bound_predicates R).2.1))
instance sub_bound : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (x - y)) (Nat.add 1 (Nat.add i j)) := (sub_eq_add_neg x y).symm ▸ add_bound_bounded_arithmetic_instances_3_3
instance max_bound_bounded_arithmetic_instances_3_3 : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (max x y)) (Nat.add i j) := tower_step_of_pointwise (T := (theta_function_properties_trace_identities_and_valuation_bounds x).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds y)) fun _ h => (max_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
instance min_bound : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (min x y)) (Nat.add i j) := tower_step_of_pointwise (T := (theta_function_properties_trace_identities_and_valuation_bounds x).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds y)) fun _ h => (min_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
end
instance div_bound_bounded_arithmetic_instances_3 [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds x) i] [shift_le_out S (covering_condition_weight_decomposition_proximity y) j] : shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds (x / y)) (Nat.add 1 (Nat.add i j)) := (div_eq_mul_inv x y).symm ▸ mul_bound_bounded_arithmetic_instances_3_3
variable [shift_le_out S (covering_condition_weight_decomposition_proximity x) i]
instance inv_pow_bound [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds b) j] : shift_le_out S (covering_condition_weight_decomposition_proximity (x ^ b)) (Nat.add 1 (Nat.add i j)) := (congrArg (shift_le_out S · _) (congrArg theta_function_properties_trace_identities_and_valuation_bounds (inv_pow x b))).mp pow_bound_bounded_arithmetic_instances_3_3
instance mul_inv_bound [shift_le_out S (covering_condition_weight_decomposition_proximity y) j] : shift_le_out S (covering_condition_weight_decomposition_proximity (x * y)) (Nat.add 1 (Nat.add i j)) := (congrArg (shift_le_out S · _) (congrArg theta_function_properties_trace_identities_and_valuation_bounds (mul_inv x y))).mpr mul_bound_bounded_arithmetic_instances_3_3
instance div_inv_bound [shift_le_out S (theta_function_properties_trace_identities_and_valuation_bounds y) j] : shift_le_out S (covering_condition_weight_decomposition_proximity (x / y)) (Nat.add 1 (Nat.add i j)) := (div_eq_mul_inv x y).symm ▸ mul_inv_bound
instance min_inv_bound [shift_le_out S (covering_condition_weight_decomposition_proximity y) j] : shift_le_out S (covering_condition_weight_decomposition_proximity (min x y)) (Nat.add i j) :=
  tower_step_of_pointwise (T := (covering_condition_weight_decomposition_proximity x).tower_le_prod (covering_condition_weight_decomposition_proximity y)) fun _ h => (min_choice x y).elim (·.symm ▸ h.1) (·.symm ▸ h.2)
end shift_le_out

example (f : ℕ → ℕ) [∀ d, shift_le_x (theta_function_properties_trace_identities_and_valuation_bounds d) (theta_function_properties_trace_identities_and_valuation_bounds (f d)) (tower_10_pow_100 3)] (x : ℝ) [shift_le_x (theta_function_properties_trace_identities_and_valuation_bounds a) (covering_condition_weight_decomposition_proximity x) (tower_10_pow_100 2)] :
    shift_le_x ((theta_function_properties_trace_identities_and_valuation_bounds a).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds b)) (theta_function_properties_trace_identities_and_valuation_bounds (∑ d ∈ range (a + 1), f d * b.factorial + ⌈2 * (a : ℝ) ^ 3 / x + 1⌉₊)) (tower_10_pow_100 4) := inferInstance
theorem eventually_and_conjunction {P Q : ℕ → Prop} (x : root_system_parameters S i theta_function_properties_trace_identities_and_valuation_bounds fun c => ∀ d ≥ c, P d) (y : root_system_parameters S j theta_function_properties_trace_identities_and_valuation_bounds fun c => ∀ d ≥ c, Q d) :
    root_system_parameters S (Nat.mul 50 (Nat.add (tower_10_pow_100 1) (Nat.add i j))) theta_function_properties_trace_identities_and_valuation_bounds fun c => ∀ d ≥ c, P d ∧ Q d := by
  obtain ⟨c, x⟩ := x
  obtain ⟨c', y⟩ := y
  exact ⟨c + c', fun d h => ⟨x d (by omega), y d (by omega)⟩⟩
example {P : ℕ → Prop} (x : root_system_parameters S i theta_function_properties_trace_identities_and_valuation_bounds fun c => ∀ d ≥ c, P d) : root_system_parameters S (Nat.mul 2500 (Nat.add (tower_10_pow_100 2) i)) theta_function_properties_trace_identities_and_valuation_bounds fun c => ∀ d ≥ c, P d :=
  (eventually_and_conjunction x x).compose_bounded_search_witness fun _ h d e => (h d e).1
theorem shift_le_x.relation_monotone_zero_level (h : a ≤ b) : shift_le_x (theta_function_properties_trace_identities_and_valuation_bounds b) (theta_function_properties_trace_identities_and_valuation_bounds a) 0 := ⟨fun _ e => h.trans e⟩
example {P : ℕ → Prop} (x : root_system_parameters S (tower_10_pow_100 3) theta_function_properties_trace_identities_and_valuation_bounds fun c => ∀ d ≥ c, P d) : root_system_parameters S (tower_10_pow_100 4) theta_function_properties_trace_identities_and_valuation_bounds fun c => ∀ d ≥ c, P d ∧ P d ∧ P d :=
  .up (by have y := x; exact eventually_and_conjunction x (eventually_and_conjunction y x))

end fast_growing_bounds_algebraic.Y
