module
public import Proofs.computable_height_bounds

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main

namespace primitive_recursive_operations

variable {α : Type*} [Primcodable α] {f g h : α → ℕ}

theorem primrec_exponentiation : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem nat_rec_equals_factorial (n : ℕ) :
    (Nat.rec 1 (fun m acc => (m + 1) * acc) n : ℕ) = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

theorem nat_factorial_primrec : Primrec Nat.factorial := by
  have h : Primrec fun n : ℕ => (Nat.rec 1 (fun m acc => (m + 1) * acc) n : ℕ) :=
    Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  exact h.of_eq nat_rec_equals_factorial

theorem binary_op_preserves_primrec (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => factorial_power_bound_computable_height_bound_parameters (f a) (g a) :=
  Primrec.nat_mul.comp (nat_factorial_primrec.comp (Primrec.nat_mul.comp (Primrec.const 2) hf))
    (primrec_exponentiation.comp (Primrec.succ.comp (Primrec.nat_mul.comp hf hg)) (Primrec.nat_mul.comp (Primrec.const 2) hf))

theorem ternary_op_preserves_primrec (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => factorial_power_bound_to_k (f a) (g a) (h a) :=
  primrec_exponentiation.comp (Primrec.nat_mul.comp (binary_op_preserves_primrec hf hg) hg) hh

theorem binary_op2_preserves_primrec (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => tower_bound_computable_height_bound_parameters (f a) (g a) :=
  primrec_exponentiation.comp (Primrec.succ.comp hf) (primrec_exponentiation.comp (Primrec.succ.comp hf) hg)

theorem ternary_op2_preserves_primrec (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => tower_times_linear (f a) (g a) (h a) :=
  Primrec.nat_mul.comp
    (binary_op2_preserves_primrec (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) hf) hh))
    (Primrec.nat_mul.comp (Primrec.succ.comp hf) (Primrec.succ.comp hg))

end primitive_recursive_operations

open primitive_recursive_operations in
theorem opaque_theorem_computable_height_bound_parameters : primitive_recursive_operations := by
  have hr : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.1 := Primrec.fst
  have hH : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hk : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hN : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hC : Primrec fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hK₂ := Primrec.nat_mul.comp (ternary_op_preserves_primrec hr hH (Primrec.const 2)) (binary_op2_preserves_primrec hr (Primrec.const 100))
  have hK := Primrec.nat_mul.comp (ternary_op_preserves_primrec hr hH hk) (binary_op2_preserves_primrec hr (Primrec.const 100))
  have h := Primrec.nat_add.comp
    (Primrec.nat_add.comp hr (Primrec.nat_mul.comp (ternary_op2_preserves_primrec hr hH hN)
      (Primrec.nat_add.comp hC (Primrec.nat_mul.comp (Primrec.const 5) hK₂))))
    (Primrec.nat_mul.comp (Primrec.const 5) hK)
  exact (h.of_eq fun _ => rfl).to_comp

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
