module
public import Proofs.power_growth_computability

@[expose] public section

namespace bounded_height_framework.height_bound_framework.witt_approximation_core

namespace primitive_recursive_bound

theorem power_four_as_iterated_multiplication (n : ℕ) : 4 ^ n = (fun x : ℕ => 4 * x)^[n] 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, pow_succ, mul_comm]

theorem function_is_primitive_recursive_primitive_recursive_bound_2 (q : ℕ) : Primrec (half_power_of_two q) := by
  have exp_nilpotent_intertiner : Primrec fun l : ℕ => (l + offset_q_plus_four q + 1) / 2 :=
    Primrec.nat_div.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp .id (.const _)) (.const _)) (.const _)
  have hmul : Primrec₂ fun (_ : ℕ) (x : ℕ) => 4 * x :=
    Primrec.nat_mul.comp₂ (Primrec₂.const 4) Primrec₂.right
  refine (Primrec.nat_sub.comp (Primrec.nat_iterate exp_nilpotent_intertiner (.const 1) hmul) (.const 1)).of_eq
    fun l => ?_
  simp only [half_power_of_two, power_four_as_iterated_multiplication]

theorem composite_function_is_primitive_recursive (q : ℕ) :
    Primrec fun l => 2 * (8 * (half_power_of_two q l + 1) ^ 2 * (l + (composite_expr_plus_2linear q + 2))) := by
  have hsucc : Primrec fun l => half_power_of_two q l + 1 :=
    Primrec.nat_add.comp (function_is_primitive_recursive_primitive_recursive_bound_2 q) (.const 1)
  refine (Primrec.nat_mul.comp (.const 2) (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (.const 8) (Primrec.nat_mul.comp hsucc hsucc))
    (Primrec.nat_add.comp .id (.const (composite_expr_plus_2linear q + 2))))).of_eq fun l => ?_
  simp only [sq, id]

theorem bound_function_is_primitive_recursive (q : ℕ) : Primrec (bound_l q) := by
  have h_degree : Primrec fun l => 2 * half_power_of_two q l :=
    Primrec.nat_mul.comp (.const 2) (function_is_primitive_recursive_primitive_recursive_bound_2 q)
  have reduce_polynomial_identity_to_S : Primrec₂ fun (_ : ℕ) (N : ℕ) => (N + 1) * N :=
    Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ Primrec₂.right (Primrec₂.const 1)) Primrec₂.right
  exact (Primrec.nat_iterate h_degree (composite_function_is_primitive_recursive q) reduce_polynomial_identity_to_S).of_eq fun l => rfl

end primitive_recursive_bound

open primitive_recursive_bound in
theorem holds_witt_approximation_core_2 : primitive_recursive_bound :=
  fun q => ⟨(function_is_primitive_recursive_primitive_recursive_bound_2 q).to_comp, (bound_function_is_primitive_recursive q).to_comp⟩

end bounded_height_framework.height_bound_framework.witt_approximation_core
