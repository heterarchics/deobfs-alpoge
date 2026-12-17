import Proofs.fast_growth_height_bounds

namespace matrix_quadratic_forms_2.ring_like_structure_on_relation

open Finset

variable {H : ℕ → ℕ} {s x y z u v w i j k l m n : ℕ}

theorem good_basis_data.le (h : good_basis_data H) (b : ℕ) : b ≤ H b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (h.2 b)

theorem good_basis_data.lift_iterate_monotone (h : good_basis_data H) (o : i ≤ j) (b : ℕ) : H^[i] b ≤ H^[j] b :=
  Function.monotone_iterate_of_id_le h.le o b

class bounded_by_iterate_transcendence_lift_instances (H : ℕ → ℕ) (s x : ℕ) (i : outParam ℕ) : Prop where
  le : good_basis_data H → x ≤ H^[i] s

structure equiv_structure (H : ℕ → ℕ) (s i : ℕ) where
  val : ℕ
  level : bounded_by_iterate_transcendence_lift_instances H s val i

attribute [instance] equiv_structure.level

namespace bounded_by_iterate_transcendence_lift_instances

theorem Le_antitone (h : bounded_by_iterate_transcendence_lift_instances H s x i) (o : i ≤ j) : bounded_by_iterate_transcendence_lift_instances H s x j := ⟨fun g => (h.le g).trans (g.lift_iterate_monotone o s)⟩

theorem lift_to_extended_index (h : x ≤ s) : bounded_by_iterate_transcendence_lift_instances H s x 0 := ⟨fun _ => h⟩

theorem hensel_derivative_val_one_factorization [a : bounded_by_iterate_transcendence_lift_instances H s x i] [b : bounded_by_iterate_transcendence_lift_instances H s y j] (h : ∀ t, x ≤ t → y ≤ t → z ≤ (t + 2) ^ (t + 2)) :
    bounded_by_iterate_transcendence_lift_instances H s z (max i j + 1) := ⟨fun g => by
  rw [Function.iterate_succ_apply']
  exact (h _ ((a.Le_antitone (le_max_left i j)).le g) ((b.Le_antitone (le_max_right i j)).le g)).trans (g.2 _)⟩

theorem pow_two_le_pow_self_iterate_bound_arithmetic (t : ℕ) : (t + 2) ^ 2 ≤ (t + 2) ^ (t + 2) := Nat.pow_le_pow_right (by omega) (by omega)

instance add [bounded_by_iterate_transcendence_lift_instances H s x i] [bounded_by_iterate_transcendence_lift_instances H s y j] : bounded_by_iterate_transcendence_lift_instances H s (no_index (x + y)) (max i j + 1) :=
  hensel_derivative_val_one_factorization (x := x) (y := y) fun t _ _ => le_trans (by nlinarith) (pow_two_le_pow_self_iterate_bound_arithmetic t)

instance mul [bounded_by_iterate_transcendence_lift_instances H s x i] [bounded_by_iterate_transcendence_lift_instances H s y j] : bounded_by_iterate_transcendence_lift_instances H s (x * y) (max i j + 1) :=
  hensel_derivative_val_one_factorization fun t a b => le_trans ((Nat.mul_le_mul a b).trans (by nlinarith)) (pow_two_le_pow_self_iterate_bound_arithmetic t)

instance pow [bounded_by_iterate_transcendence_lift_instances H s x i] [bounded_by_iterate_transcendence_lift_instances H s y j] : bounded_by_iterate_transcendence_lift_instances H s (x ^ y) (max i j + 1) :=
  hensel_derivative_val_one_factorization (x := x) (y := y) fun t _ _ =>
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

instance computable_factorial_computable_function_closure_5 [bounded_by_iterate_transcendence_lift_instances H s x i] : bounded_by_iterate_transcendence_lift_instances H s x.factorial (max i i + 1) :=
  ⟨fun g => x.factorial_le_pow.trans ((pow (x := x) (y := x)).le g)⟩

theorem bounded_small_number (h : x ≤ 10 ^ 4) : bounded_by_iterate_transcendence_lift_instances H s x 2 := ⟨fun g => by
  have : 4 ≤ H s := (Nat.pow_le_pow_left (Nat.le_add_left 2 s) 2).trans ((pow_two_le_pow_self_iterate_bound_arithmetic s).trans (g.2 s))
  exact h.trans (le_trans (by norm_num) ((g.2 4).trans (g.1 this)))⟩

instance : bounded_by_iterate_transcendence_lift_instances H s 0 2 := bounded_small_number (by decide)
instance : bounded_by_iterate_transcendence_lift_instances H s 1 2 := bounded_small_number (by decide)
instance : bounded_by_iterate_transcendence_lift_instances H s 2 2 := bounded_small_number (by decide)
instance : bounded_by_iterate_transcendence_lift_instances H s 3 2 := bounded_small_number (by decide)
instance : bounded_by_iterate_transcendence_lift_instances H s 4 2 := bounded_small_number (by decide)
instance : bounded_by_iterate_transcendence_lift_instances H s 5 2 := bounded_small_number (by decide)
instance : bounded_by_iterate_transcendence_lift_instances H s 8 2 := bounded_small_number (by decide)
instance : bounded_by_iterate_transcendence_lift_instances H s 9 2 := bounded_small_number (by decide)
instance : bounded_by_iterate_transcendence_lift_instances H s 10 2 := bounded_small_number (by decide)
instance : bounded_by_iterate_transcendence_lift_instances H s 16 2 := bounded_small_number (by decide)
instance : bounded_by_iterate_transcendence_lift_instances H s 32 2 := bounded_small_number (by decide)
instance : bounded_by_iterate_transcendence_lift_instances H s 48 2 := bounded_small_number (by decide)

instance G_sum {f : ℕ → ℕ} [a : bounded_by_iterate_transcendence_lift_instances H s x i] [b : ∀ g : equiv_structure H s i, bounded_by_iterate_transcendence_lift_instances H s (f g.val) j] :
    bounded_by_iterate_transcendence_lift_instances H s (∑ g ∈ range x, f g) (max i j + 1) :=
  have : bounded_by_iterate_transcendence_lift_instances H s (H^[j] s) j := ⟨fun _ => le_rfl⟩
  ⟨fun g => (sum_le_card_nsmul _ _ _ fun t o => (b ⟨t, ⟨fun _ => (mem_range.1 o).le.trans (a.le g)⟩⟩).le g).trans (by
    rw [card_range]
    exact (mul (x := x) (y := H^[j] s)).le g)⟩

instance padic_alg_cl_list_sum {f : ℕ → ℕ} [bounded_by_iterate_transcendence_lift_instances H s x i] [∀ g : equiv_structure H s i, bounded_by_iterate_transcendence_lift_instances H s (f g.val) j] :
    bounded_by_iterate_transcendence_lift_instances H s ((List.range x).map f).sum (max i j + 1) := G_sum

theorem shift_y (c : ℕ) (h : ∀ t, (∀ y j, j ≤ i → bounded_by_iterate_transcendence_lift_instances H s y j → bounded_by_iterate_transcendence_lift_instances H t y 0) → bounded_by_iterate_transcendence_lift_instances H t x c) :
    bounded_by_iterate_transcendence_lift_instances H s x (i + c) := ⟨fun g => by
  rw [add_comm, Function.iterate_add_apply]
  exact (h _ fun y j o a => lift_to_extended_index ((a.Le_antitone o).le g)).le g⟩

variable [a : bounded_by_iterate_transcendence_lift_instances H s x i] [b : bounded_by_iterate_transcendence_lift_instances H s y j] [c : bounded_by_iterate_transcendence_lift_instances H s z k] [d : bounded_by_iterate_transcendence_lift_instances H s u l] [e : bounded_by_iterate_transcendence_lift_instances H s v m]
  [f : bounded_by_iterate_transcendence_lift_instances H s w n] {r q : ℕ}

variable (x)

include a in
theorem lift_single_arg (h : ∀ t [bounded_by_iterate_transcendence_lift_instances H t x 0], bounded_by_iterate_transcendence_lift_instances H t r q) : bounded_by_iterate_transcendence_lift_instances H s r (i + q) :=
  shift_y q fun t o => @h t (o _ _ le_rfl a)

variable (y)

include a b in
theorem lift₂ (h : ∀ t [bounded_by_iterate_transcendence_lift_instances H t x 0] [bounded_by_iterate_transcendence_lift_instances H t y 0], bounded_by_iterate_transcendence_lift_instances H t r q) : bounded_by_iterate_transcendence_lift_instances H s r (max i j + q) :=
  shift_y q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b)

variable (z)

include a b c in
theorem lift₃ (h : ∀ t [bounded_by_iterate_transcendence_lift_instances H t x 0] [bounded_by_iterate_transcendence_lift_instances H t y 0] [bounded_by_iterate_transcendence_lift_instances H t z 0], bounded_by_iterate_transcendence_lift_instances H t r q) :
    bounded_by_iterate_transcendence_lift_instances H s r (max i (max j k) + q) :=
  shift_y q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c)

variable (u)

include a b c d in
theorem lift_quadruple (h : ∀ t [bounded_by_iterate_transcendence_lift_instances H t x 0] [bounded_by_iterate_transcendence_lift_instances H t y 0] [bounded_by_iterate_transcendence_lift_instances H t z 0] [bounded_by_iterate_transcendence_lift_instances H t u 0], bounded_by_iterate_transcendence_lift_instances H t r q) :
    bounded_by_iterate_transcendence_lift_instances H s r (max i (max j (max k l)) + q) :=
  shift_y q fun t o => @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d)

variable (v)

include a b c d e in
theorem lift_quintuple (h : ∀ t [bounded_by_iterate_transcendence_lift_instances H t x 0] [bounded_by_iterate_transcendence_lift_instances H t y 0] [bounded_by_iterate_transcendence_lift_instances H t z 0] [bounded_by_iterate_transcendence_lift_instances H t u 0] [bounded_by_iterate_transcendence_lift_instances H t v 0], bounded_by_iterate_transcendence_lift_instances H t r q) :
    bounded_by_iterate_transcendence_lift_instances H s r (max i (max j (max k (max l m))) + q) := shift_y q fun t o =>
  @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d) (o _ _ (by omega) e)

variable (w)

include a b c d e f in
theorem lift_sextuple (h : ∀ t [bounded_by_iterate_transcendence_lift_instances H t x 0] [bounded_by_iterate_transcendence_lift_instances H t y 0] [bounded_by_iterate_transcendence_lift_instances H t z 0] [bounded_by_iterate_transcendence_lift_instances H t u 0] [bounded_by_iterate_transcendence_lift_instances H t v 0] [bounded_by_iterate_transcendence_lift_instances H t w 0],
    bounded_by_iterate_transcendence_lift_instances H t r q) : bounded_by_iterate_transcendence_lift_instances H s r (max i (max j (max k (max l (max m n)))) + q) := shift_y q fun t o =>
  @h t (o _ _ (by omega) a) (o _ _ (by omega) b) (o _ _ (by omega) c) (o _ _ (by omega) d) (o _ _ (by omega) e)
    (o _ _ (by omega) f)

end bounded_by_iterate_transcendence_lift_instances

theorem bounded_by_iterate_transcendence_lift_instances.G_le_f_omega (g : good_basis_data H) (h : bounded_by_iterate_transcendence_lift_instances H s x i) (o : bounded_by_iterate_transcendence_lift_instances H s i j) (p : j ≤ 99) : x ≤ iterated_99_composition H s :=
  (h.le g).trans (g.lift_iterate_monotone ((o.Le_antitone p).le g) s)

theorem good_basis_data.G_le_f_omega (g : good_basis_data H) (b : ℕ) : H b ≤ iterated_99_composition H b :=
  bounded_by_iterate_transcendence_lift_instances.G_le_f_omega (i := 1) g ⟨fun _ => le_rfl⟩ inferInstance (by decide)

theorem good_basis_data.iterated_99_composition (g : good_basis_data H) : good_basis_data (iterated_99_composition H) :=
  ⟨fun _ _ o => (g.1.iterate _ o).trans (g.lift_iterate_monotone (g.1.iterate 99 o) _), fun b => (g.2 b).trans (g.G_le_f_omega b)⟩

theorem bounded_by_iterate_transcendence_lift_instances.iterate {A : Type} {F : A → A} {P : ℕ → A → Prop} {a : A} (c : ℕ) (zero : P i a)
    (succ : ∀ j b, i ≤ j → P j b → P (j + c) (F b)) (n : ℕ) : P (i + n * c) (F^[n] a) := by
  induction n with
  | zero => simpa using zero
  | succ n o => rw [Function.iterate_succ_apply', Nat.succ_mul, ← add_assoc]; exact succ _ _ le_self_add o

class subadditive_bound_class (H : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop where
  le : ∀ n d, C n d ≤ H (n + d)

instance (priority := 100) bounded_by_iterate_transcendence_lift_instances.pullback_section_to_ring {C : ℕ → ℕ → ℕ} [h : subadditive_bound_class H C] [bounded_by_iterate_transcendence_lift_instances H s x i] [bounded_by_iterate_transcendence_lift_instances H s y j] :
    bounded_by_iterate_transcendence_lift_instances H s (C x y) (max i j + 1 + 1) := ⟨fun g => by
  rw [Function.iterate_succ_apply']
  exact (h.le x y).trans (g.1 ((bounded_by_iterate_transcendence_lift_instances.add (x := x) (y := y)).le g))⟩

abbrev relation_path_of_length (H : ℕ → ℕ) (e : ℕ → ℕ → ℕ) : Prop := subadditive_bound_class H fun k => schmidt_evertse_ferretti_toolkit.bound (e k)

instance {e : ℕ → ℕ} [h : relation_path_of_length H fun _ => e] [a : bounded_by_iterate_transcendence_lift_instances H s x i] : bounded_by_iterate_transcendence_lift_instances H s (schmidt_evertse_ferretti_toolkit.bound e x) (i + 1) :=
  ⟨fun g => by
    rw [Function.iterate_succ_apply']
    exact (h.le 0 x).trans (g.1 ((zero_add x).trans_le (a.le g)))⟩

theorem map_length_sum_formula (b k : ℕ) : ((bounded_integer_lists_iterated b k).map List.length).sum = (2 * b + 1) ^ k * k := by
  have : (bounded_integer_lists_iterated b k).length = (2 * b + 1) ^ k ∧ ∀ l ∈ bounded_integer_lists_iterated b k, l.length = k := by
    unfold bounded_integer_lists_iterated
    induction k with
    | zero => simp
    | succ k o =>
      have e : (galois_stabilizer_arithmetic.homogeneous_prime_annihilator.int_interval_list b).length = 2 * b + 1 := by simp [galois_stabilizer_arithmetic.homogeneous_prime_annihilator.int_interval_list]
      rw [Function.iterate_succ_apply']
      refine ⟨by simp [List.length_flatMap, e, o.1, pow_succ], ?_⟩
      simp only [List.mem_flatMap, List.mem_map]
      rintro _ ⟨l, hl, x, -, rfl⟩
      simp [o.2 l hl]
  rw [List.sum_eq_length_nsmul _ k (List.forall_mem_map.2 this.2), List.length_map, this.1, smul_eq_mul]

theorem subadditive_bound_class.bound {e : ℕ → ℕ → ℕ} [subadditive_bound_class H e] (g : good_basis_data H) : relation_path_of_length (iterated_99_composition H) e :=
  ⟨fun k n => by
    have a : bounded_by_iterate_transcendence_lift_instances H (k + n) n 0 := .lift_to_extended_index le_add_self
    refine (bounded_by_iterate_transcendence_lift_instances.iterate (P := fun j b => bounded_by_iterate_transcendence_lift_instances H (k + n) b j) 16 a (fun j b _ _ => ?_) (n + 1)).G_le_f_omega g
      inferInstance (by decide)
    have : bounded_by_iterate_transcendence_lift_instances H (k + n) k j := (bounded_by_iterate_transcendence_lift_instances.lift_to_extended_index le_self_add).Le_antitone j.zero_le
    exact max_self j ▸ bounded_by_iterate_transcendence_lift_instances.lift₂ b k fun _ => by
      unfold schmidt_evertse_ferretti_toolkit.hensel_derivative_val_one_factorization
      exact .Le_antitone inferInstance (by decide)⟩

end matrix_quadratic_forms_2.ring_like_structure_on_relation
