import Proofs.polynomial_tower_bound
import Proofs.empty_module_13
import Proofs.hydra_growth_complexity
import Proofs.diophantine_log_bounds
import Proofs.diophantine_conditions_2
import Proofs.height_bound_dimensions
import Proofs.empty_module_8

namespace bounded_height_framework.growth_bound_monotonicity
open diophantine_approximation_height_bounds

def helper_fn_n (n : ℕ) : ℕ := sub_fin_succ 3 (12 * n + 90)

def helper_fn_d_n (d n : ℕ) : ℕ := sub_fin_succ 2 (2500 * 2 ^ d * (n + 2))

def helper_fn_d_n_alt (d n : ℕ) : ℕ := sub_fin_succ (100 * (d + 1)) (d + n)

theorem bound_1_over_n_plus_1 (n : ℕ) : abc_inequality (1 / (n + 1)) (helper_fn_n n) := forall_n_abc_inequality_holds n

theorem bound_d_n_exponential (d n : ℕ) : extended_graph_type d (1 / (n + 1)) (helper_fn_d_n d n) := opaque_divisibility_property_holds d n

theorem bound_d_n_alt (d n : ℕ) : height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (helper_fn_d_n_alt d n) := height_bound_implications.from_3 d n

theorem is_primrec2 : Primrec₂ sub_fin_succ := by
  have e : ∀ h x, (fun y => 2 ^ y)^[h] x = sub_fin_succ h x := fun h x => by
    induction h with
    | zero => rfl
    | succ h ih => rw [Function.iterate_succ_apply', ih, sub_fin_succ]
  exact (Primrec.nat_iterate (h := fun (_ : ℕ × ℕ) y => 2 ^ y) .fst .snd
    ((tower_double_exp_bound.primrec_of_opaque_fn 1).comp .snd).to₂).of_eq fun p => e p.1 p.2

theorem helper_fn_n_is_primrec : Primrec helper_fn_n :=
  is_primrec2.comp (.const 3) (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 12) .id) (.const 90))

theorem helper_fn_d_n_is_primrec2 : Primrec₂ helper_fn_d_n :=
  have top (c : ℕ) : Primrec₂ fun d n : ℕ => sub_fin_succ 2 (c * sub_fin_succ 1 d * (n + 2)) :=
    is_primrec2.comp (.const 2) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const c)
      (is_primrec2.comp (.const 1) .fst)) (Primrec.nat_add.comp .snd (.const 2)))
  top 2500

theorem helper_fn_d_n_alt_is_primrec2 : Primrec₂ helper_fn_d_n_alt :=
  have top (c : ℕ) : Primrec₂ fun d n : ℕ => sub_fin_succ (c * (d + 1)) (d + n) :=
    is_primrec2.comp (Primrec.nat_mul.comp (.const c) (Primrec.succ.comp .fst)) Primrec.nat_add
  top 100

end bounded_height_framework.growth_bound_monotonicity
