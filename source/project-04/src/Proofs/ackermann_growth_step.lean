import Proofs.schanuel_height_bound
import Proofs.iterated_ackermann_hierarchy

namespace bounded_height_framework.transcendence_schanuel

open V.algebraic_independence_bounding transcendence_height_bounds valuation_transcendence

theorem prodLift_x (mono : algebraic_independence_derivations.bounded_degree_algebraic_independence_prop) {m : ℕ} (hm : 16 ≤ m) (levels : step_finite_decomposition fun n => n * 2 ^ 2 ^ (n + 12))
    {P : (ℕ → ℕ) → Prop} (step : ∀ G G', Lift G G' → field_nonvanishing_polynomial G → P G') :
    (schanuel_height_bound_condition fun g => ack (m + 3) (g + 5)) ∧ (field_nonvanishing_polynomial fun g => ack (m + 5) (g + 5)) ∧
      P fun g => ack (m + 5) (g + 5) := by
  have k := algebraic_independence_derivations.iterated_ack_satisfies_full_closure_structure hm
  have k' := algebraic_independence_derivations.iterated_ack_satisfies_full_closure_structure (hm.trans m.le_succ)
  have hK' : good_function_structure_probabilistic_independence_bounds (ack (m + 1))^[5] := ackermann_iterate_good (by omega)
  have up : ∀ b, iterated_99_composition (ack m)^[5] b ≤ (ack (m + 1))^[5] b := iterate_bound_for_dominated_function (by omega) fun _ => le_rfl
  have top : ∀ b, iterated_99_composition (iterated_99_composition (iterated_99_composition (ack (m + 1))^[5])) b ≤ ack (m + 5) (b + 5) := fun b =>
    (iterate_bound_for_dominated_function (by omega) (iterate_bound_for_dominated_function (by omega) (iterate_bound_for_dominated_function (m := m + 1) (by omega) fun _ => le_rfl)) b).trans
      (algebraic_independence_derivations.iterated_ack_upper_bound _ b)
  have two := algebraic_independence_derivations.double_iterated_ack_bound (m := m) (by omega)
  have le := algebraic_independence_derivations.iterated_ack_dominates_threshold mono hm
  have mid := hK'.pow_99_iterate_bounded_by_f_omega (i := 2) (by norm_num)
  generalize iterated_99_composition (ack m)^[5] = G at *
  generalize (ack (m + 1))^[5] = K at *
  have hG := k.good
  have pull_preserves_finite_type := hG.lift_induction_step 1 fun _ h => lift_preserves_growth_property_transcendence_schanuel levels (fun n hn => Nat.mul_pos hn (Nat.two_pow_pos _))
    (fun n => hG.up (hG.entropy_subadditive (hG.le_iterate_self 5 n) (hG.two_pow_le_next_iterate (hG.two_pow_le_next_iterate (hG.c_plus_8_le_C (hG.le_iterate_self 2 n)
      (le_trans (by norm_num) (hG.thousand_le_double_iterate n)))))) (by norm_num)) h (le.at hG 1)
  have hH := k'.good.iterated_99_composition
  have linear_form_of_set := hH.lift_induction_step 0 fun _ h => lift_height_bound_transfer k'.good k'.good.G_le_f_omega h k'.f_is_additive k'.reduce_to_single_pivot
    (pull_preserves_finite_type _ fun b => (hG.1.iterate_le_of_le up _ b).trans (mid b))
  exact ⟨pull_preserves_finite_type.next hG (by norm_num) _ two, linear_form_of_set.next hH (by norm_num) _ top,
    (hH.lift_induction_step 1 fun _ h => step _ _ h (linear_form_of_set.at hH 1)).next hH (by norm_num) _ top⟩

end bounded_height_framework.transcendence_schanuel
