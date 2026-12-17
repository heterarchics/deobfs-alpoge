import Proofs.abc_inequality_log
import Proofs.tower_function_bounds
import Proofs.reciprocal_integer_bound
import Proofs.diophantine_conditions
import Proofs.diophantine_log_inequality

namespace bounded_height_framework.tower_double_exp_bound
open diophantine_approximation_height_bounds

theorem monotone_tower_double_exp_bound {h h' x y : ℕ} (hh : h ≤ h') (hx : x ≤ y) : sub_fin_succ h x ≤ sub_fin_succ h' y := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hh
  induction i with
  | zero => exact E.hydra_growth_complexity_bounds.tower_function_monotone_in_second_arg h hx
  | succ i ih => exact (ih (Nat.le_add_right _ _)).trans Nat.lt_two_pow_self.le

theorem primrec_of_opaque_fn (h : ℕ) : Primrec (sub_fin_succ h) := by
  induction h with
  | zero => exact .id
  | succ h ih => exact (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (.const 2) ih

theorem eps_monotone {d : ℕ} {ε A A' : ℝ} (h : extended_graph_type d ε A) (hA : A ≤ A') : extended_graph_type d ε A' := fun F _ _ hF x h0 h1 =>
  (h F hF x h0 h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hA (zero_le_one.trans (height_bound_monomial_system.discriminant_log_bound_at_least_one_height_bound_monomial_system F))))

theorem diophantine_approx_natural {h x : ℕ} (n : ℕ) (hh : 3 ≤ h) (hx : 12 * n + 90 ≤ x) : abc_inequality (1 / (n + 1)) (sub_fin_succ h x : ℕ) :=
  fun a b c ha hb hab e => (forall_n_abc_inequality_holds n a b c ha hb hab e).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (monotone_tower_double_exp_bound hh hx)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem bound_for_scaled_opaque_expr {h c : ℕ} (d t : ℕ) (hh : 2 ≤ h) (hc : 2500 ≤ c) : extended_graph_type d (1 / (t + 1)) (sub_fin_succ h (c * 2 ^ d * (t + 2)) : ℕ) :=
  eps_monotone (opaque_divisibility_property_holds d t) (Nat.cast_le.2 (monotone_tower_double_exp_bound hh (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))))

theorem opaque_prop_4 : diophantine_approximation_claim := fun n => diophantine_approx_natural n le_rfl (by omega)
theorem opaque_prop_3 : forall_n_diophantine_condition_def := fun n => diophantine_approx_natural n le_rfl (by omega)
theorem opaque_prop_2 : one_over_n_plus_one_property_with_bound := fun n => diophantine_approx_natural n (by norm_num) (by omega)
theorem opaque_prop : growth_bound_prop_diophantine_approximation_height_bounds := fun n => diophantine_approx_natural n (by norm_num) (by omega)
theorem effective_abc_conjecture_holds_tower_double_exp_bound : effective_abc_conjecture :=
  ⟨fun n => sub_fin_succ 3 (12 * n + 90), ((primrec_of_opaque_fn 3).comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (.const 12) .id) (.const 90))).to_comp, forall_n_abc_inequality_holds⟩
theorem log_inequality_triple_bound_holds : log_inequality_triple_bound := fun a b c ha hb hab e hc hl => by
  have h := Real.log_natCast_nonneg c
  exact (coprime_log_inequality_holds a b c ha hb hab e hc (by linarith)).trans
    (div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith))

theorem forall_d_t_diophantine_condition_holds : forall_d_t_diophantine_condition_def := fun d t => bound_for_scaled_opaque_expr d t le_rfl (by norm_num)
theorem diophantine_approx_nat_valued : d_over_t_plus_one_property_with_bound := fun d t => bound_for_scaled_opaque_expr d t (by norm_num) (by norm_num)
theorem generalized_growth_bound_holds : generalized_growth_bound_prop := fun d t => by
  rw [pow_add, mul_comm (2 ^ d)]
  exact bound_for_scaled_opaque_expr d t (by norm_num) (by norm_num)
theorem exists_computable_two_arg_approximant : exists_computable_approximant_two_arg := by
  have pow : Primrec fun d : ℕ => 2 ^ d := primrec_of_opaque_fn 1
  have top (c : ℕ) : Primrec₂ fun d t : ℕ => sub_fin_succ 2 (c * 2 ^ d * (t + 2)) :=
    (primrec_of_opaque_fn 2).comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const c) (pow.comp .fst))
      (Primrec.nat_add.comp .snd (.const 2)))
  exact ⟨_, (top 2500).to_comp, opaque_divisibility_property_holds⟩
theorem exists_computable_one_arg_approximant : exists_computable_approximant_one_arg :=
  let ⟨A, hA, h⟩ := exists_computable_two_arg_approximant
  ⟨_, fun d => A d 0, hA.comp .id (.const 0), fun d => h d 0⟩
theorem uniformly_bounded_finite_collection : bounded_height_for_all_epsilon := fun ε hε d => by
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  exact ⟨_, fun F _ _ hF x h0 h1 => (opaque_divisibility_property_holds d t F hF x h0 h1).trans
    (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (nonneg_bounded_height_framework x)) le_rfl)⟩

end bounded_height_framework.tower_double_exp_bound
