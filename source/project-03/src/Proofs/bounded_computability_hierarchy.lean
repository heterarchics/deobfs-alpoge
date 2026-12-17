import Proofs.computable_fn_closure

namespace matrix_quadratic_forms

variable {α : Type} [Primcodable α] {s f f' : α → ℕ} {i j c : ℕ}

structure bounded_computable_fn (s : α → ℕ) (i : ℕ) (f : α → ℕ) : Prop where
  computable_pred_prime_specialization : Computable f
  le : ∀ a, f a ≤ ack 4 (s a + 2 * i + 1)

namespace bounded_computable_fn

theorem mono (h : bounded_computable_fn s i f) (o : i ≤ j) : bounded_computable_fn s j f :=
  ⟨h.1, fun a => (h.2 a).trans (ack_mono_right 4 (by omega))⟩

theorem pair_def (h : Computable f) (o : ∀ a, f a ≤ s a) : bounded_computable_fn s 0 f :=
  ⟨h, fun a => (o a).trans ((Nat.le_succ _).trans (lt_ack_right _ _).le)⟩

theorem const (o : c ≤ 99) : bounded_computable_fn s i fun _ => c := ⟨.const c, fun a => by
  refine le_trans ?_ (ack_mono_right 4 (Nat.le_add_left 1 _))
  rw [ack_succ_succ, ack_succ_zero, ack_three, ack_three]
  omega⟩

private theorem hensel_derivative_val_one_factorization (h : bounded_computable_fn s i f) (h' : bounded_computable_fn s i f') {u : α → ℕ} (hu : Computable u)
    (o : ∀ a t, f a ≤ t → f' a ≤ t → u a ≤ (t + 2) ^ (t + 2)) : bounded_computable_fn s (i + 1) u := ⟨hu, fun a => by
  refine (o a _ (h.2 a) (h'.2 a)).trans ?_
  rw [show s a + 2 * (i + 1) + 1 = s a + 2 * i + 1 + 1 + 1 by omega, ack_succ_succ 3 (_ + 1 + 1), ack_succ_succ 3 (_ + 1)]
  generalize ack 4 _ = t
  have e : (t + 2) ^ 2 ≤ ack 3 t := by simpa only [ack_zero] using ack_add_one_sq_lt_ack_add_three 0 t
  refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ?_
  rw [← pow_mul, ← sq]
  refine (Nat.pow_le_pow_right two_pos e).trans ?_
  have := Nat.two_pow_pos (ack 3 t)
  rw [ack_three (ack 3 t), pow_add]
  omega⟩

private theorem pow_two_le_pow_self_bounded_computability_hierarchy (t : ℕ) : (t + 2) ^ 2 ≤ (t + 2) ^ (t + 2) := Nat.pow_le_pow_right t.succ.succ_pos le_add_self

theorem add (h : bounded_computable_fn s i f) (h' : bounded_computable_fn s i f') : bounded_computable_fn s (i + 1) fun a => f a + f' a :=
  hensel_derivative_val_one_factorization h h' (number_field_discriminant_height_bounds.computable_function_closure_3.add h.1 h'.1) fun _ t _ _ => (pow_two_le_pow_self_bounded_computability_hierarchy t).trans' (by nlinarith)

theorem mul (h : bounded_computable_fn s i f) (h' : bounded_computable_fn s i f') : bounded_computable_fn s (i + 1) fun a => f a * f' a :=
  hensel_derivative_val_one_factorization h h' (number_field_discriminant_height_bounds.computable_function_closure_3.mul h.1 h'.1) fun _ t _ _ => (pow_two_le_pow_self_bounded_computability_hierarchy t).trans' (by rw [sq]; gcongr <;> omega)

theorem pow (h : bounded_computable_fn s i f) (h' : bounded_computable_fn s i f') : bounded_computable_fn s (i + 1) fun a => f a ^ f' a :=
  hensel_derivative_val_one_factorization h h' (number_field_discriminant_height_bounds.computable_function_closure_3.pow h.1 h'.1) fun _ _ _ _ => by gcongr <;> omega

theorem computable_factorial_computable_function_closure_5 (h : bounded_computable_fn s i f) : bounded_computable_fn s (i + 1) fun a => (f a).factorial :=
  ⟨number_field_discriminant_height_bounds.computable_function_closure_3.computable_factorial_computable_function_closure_5 h.1, fun a => (f a).factorial_le_pow.trans ((h.pow h).2 a)⟩

theorem ack5_bound_at_level_250 (h : bounded_computable_fn s i f) (o : i ≤ 250) (a : α) : f a ≤ ack 5 (s a + 5) := by
  rw [ack_succ_succ]
  refine (h.2 a).trans (ack_mono_right 4 (le_trans ?_ ((ack_succ_right_le_ack_succ_left 3 _).trans
    (ack_succ_right_le_ack_succ_left 4 _))))
  have := (s a).lt_two_pow_self
  rw [ack_three, show s a + 4 + 1 + 1 + 3 = s a + 9 from rfl, pow_add]
  omega

end bounded_computable_fn

end matrix_quadratic_forms
