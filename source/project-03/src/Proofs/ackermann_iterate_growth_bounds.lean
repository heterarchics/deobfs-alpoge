import Proofs.iterated_bound_shifts
import Proofs.iterate_bound_shifts
import Proofs.effective_height_bound
import Proofs.iterated_ackermann_bound

namespace bounded_height_framework.recursive_bound_theorems.effective_height_bound_results

open bounded_height_framework.gaussian_theta_transformations bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift bounded_height_framework.gaussian_theta_transformations.additive_pair_structure bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation matrix_quadratic_forms
open bounded_height_framework.bounded_integral_presentation (iterated_exp_growth tower_double_exp_ackermann_4_bound)

variable {m m' c b x : ℕ}

theorem ack_iterate_monotone_in_m (h : m ≤ m') (i b : ℕ) : (ack m)^[i] b ≤ (ack m')^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (ack_mono_right m ih).trans (ack_mono_left _ h)

theorem ack_iterate_five_derivation_bound (hm : 4 ≤ m) : good_function_structure_probabilistic_independence_bounds (ack m)^[5] :=
  ⟨(ack_mono_right m).iterate 5, fun b => (tower_double_exp_ackermann_4_bound b).trans (ack_iterate_monotone_in_m hm 5 b)⟩

theorem ack_iterate_bound_step (hm : 4 ≤ m) (hx : x ≤ ((ack m)^[5])^[c] b) (hc : c ≤ 10 ^ 9) : x ≤ (ack (m + 1))^[5] b :=
  have h := ack_iterate_five_derivation_bound hm
  hx.trans ((h.iterate_le_bounded_iterate (h.up (hc.trans (h.billion_le_triple_iterate b)) (by omega))).trans
    (iterate_bound_for_dominated_function hm (fun _ => le_rfl) b))

theorem E_bounded_by_ack5_iterate5 (k : ℕ) : E.e_base_sequence k ≤ (ack 5)^[5] k := by
  have h := ack_iterate_five_derivation_bound (le_refl 4)
  have small : E.hydra_growth_complexity_bounds.equiv_structure 0 (k + 20) 0 k :=
    E.hydra_growth_complexity_bounds.tower_bound_of_single_exp (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have h₁ : E.e_base_sequence k ≤ ack 4 (8 + (k + 20 + 130)) :=
    le_trans (E.hydra_growth_complexity_bounds.bound_tower_function_bounds_4 (by omega) small) (helper_function_bounded_by_ack4 8 (k + 20 + 130))
  have h₂ : k + 158 ≤ ((ack 4)^[5])^[2 + 1] k := h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.le_iterate_self 2 k) (iterate_ge_thousand h (by omega) le_rfl)
  have h₃ : ∀ t, ack 4 t ≤ (ack 4)^[5] t := fun t => Function.id_le_iterate_of_id_le
    (fun s => (lt_ack_right 4 s).le) 4 (ack 4 t)
  refine ack_iterate_bound_step le_rfl (c := 2 + 1 + 1) (h₁.trans ?_) (by omega)
  rw [show 8 + (k + 20 + 130) = k + 158 by omega]
  exact pointwise_bound_implies_binary_bound h h₃ h₂

theorem opaque_fn_bounded_by_ack10_iterate5 (t : ℕ) : iterated_exp_growth t ≤ (ack 10)^[5] t := iterate_iterate_ack_bound tower_double_exp_ackermann_4_bound 6 t

theorem opaque_fn_bounded_by_ack14_iterate5 (t : ℕ) : iterated_function_with_sum (double_sum_bound_frame_existence_vanishing_bounds explicit_height_constant_gaussian_theta_transformations) t ≤ (ack 14)^[5] t := by
  have h := ack_iterate_five_derivation_bound (show 4 ≤ 10 by omega)
  have base : ∀ b, iterated_exp_growth b + ∑ j ∈ Finset.range (b + 1), double_sum_bound_frame_existence_vanishing_bounds explicit_height_constant_gaussian_theta_transformations j ≤ (ack 11)^[5] b :=
    fun b => ack_iterate_bound_step (by omega) (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.up (i := 1) (opaque_fn_bounded_by_ack10_iterate5 b) (by omega))
      (norm_finset_sum_le_padic_norm_bounds_and_embeddings h (n := 2 + 1) 4992 (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.le_iterate_self 2 b) (iterate_ge_thousand h (by omega) le_rfl)) fun _ hi =>
        slope_one_var_iterated_bound_4992 h (fun _ _ _ hx hy => h.up (binary_op3_iterated_bound_49 h hx hy) (by omega)) hi)) (by omega)
  have h₁ := iterate_bound_for_dominated_function (by omega) base
  have h₂ := iterate_bound_for_dominated_function (by omega) h₁
  have h₃ := iterate_bound_for_dominated_function (by omega) h₂ t
  rwa [iterated_function_with_sum, Function.iterate_succ_apply' iterated_99_composition, Function.iterate_succ_apply' iterated_99_composition, Function.iterate_one]

section
variable {H S G G₁ : ℕ → ℕ} {n y z u : ℕ} (h : good_function_structure_probabilistic_independence_bounds H)
include h

theorem composite_growth_bound_iterate_shift (hS : iterate_bound_prop_iterated_operation_bounds H b 4 S) (hB : iterate_bound_prop_iterated_operation_bounds H b 1 E.e_base_sequence) (hG : iterate_bound_prop_iterated_operation_bounds H b 1 G) (hG₁ : iterate_bound_prop_iterated_operation_bounds H b 1 G₁)
    (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    composite_growth_bound_effective_height_bound_results S G G₁ x y z u ≤ H^[n + 6806] b := by
  unfold composite_growth_bound_effective_height_bound_results
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply hS
    | apply hB | apply hG | apply hG₁ | apply five_arg_composite_bound_n_plus_6803 h | apply ternary_operation_one_iterated_bound h
    | apply four_arg_composite_bound_n_plus_3154 h | apply iterate_bound_shift h | apply five_fn_composite_bound_n_plus_3110 h
    | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le

theorem opaque_binary_fn_bound_ack_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) : pair_function_degree_bound_effective_height_bound_results x y ≤ H^[n + 604] b := by
  unfold pair_function_degree_bound_effective_height_bound_results to_fin_n
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega)
    | apply three_fn_composite_bound_n_plus_601 h | apply binary_op1_iterate_bound h | apply unary_op9_iterated_bound_202 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le

end

theorem bounded_by_ack6 (g n : ℕ) : pair_function_degree_bound_effective_height_bound_results g n ≤ ack 6 (g + n + 5) := by
  rw [Nat.add_comm]
  exact (ack_iterate_bound_step le_rfl (opaque_binary_fn_bound_ack_iterate (ack_iterate_five_derivation_bound le_rfl) (n := 0) (Nat.le_add_right g n)
    (Nat.le_add_left n g)) (by omega)).trans (iterate_ack_bound_algebraic_independence_bounding 5 5 _)

theorem bounded_by_ack16 (g n M d : ℕ) : four_arg_composite_growth_bound g n M d ≤ ack 16 (g + n + M + d + 5) := by
  have h := ack_iterate_five_derivation_bound (show 4 ≤ 14 by omega)
  have le : ∀ {t : ℕ}, t ≤ g + n + M + d → t ≤ ((ack 14)^[5])^[0] (g + n + M + d) := id
  rw [Nat.add_comm]
  refine (ack_iterate_bound_step (by omega) (composite_growth_bound_iterate_shift h (fun _ _ hx => ?_)
    (pointwise_bound_implies_binary_bound h fun t => (E_bounded_by_ack5_iterate5 t).trans (ack_iterate_monotone_in_m (by omega) 5 t))
    (pointwise_bound_implies_binary_bound h fun t => (opaque_fn_bounded_by_ack10_iterate5 t).trans (ack_iterate_monotone_in_m (by omega) 5 t))
    (pointwise_bound_implies_binary_bound h fun t => (iterate_bound_for_dominated_function (m := 11) (by omega) (iterate_bound_for_dominated_function (by omega) opaque_fn_bounded_by_ack10_iterate5) t).trans
      (ack_iterate_monotone_in_m (by omega) 5 t))
    (le (by omega)) (le (by omega)) (le (by omega)) (le (by omega))) (by omega)).trans (iterate_ack_bound_algebraic_independence_bounding 15 5 _)
  exact h.dual_scalar_mul_le (iterate_ge_thousand h (by omega) (by omega)) (h.up (pointwise_bound_implies_binary_bound h opaque_fn_bounded_by_ack14_iterate5 hx) (by omega))

theorem computable_effective_height_bound_results : Computable₂ pair_function_degree_bound_effective_height_bound_results :=
  computable_gaussian_theta_transformations_3 computable_four_times_shifted (.const 4) counting_function_computable

theorem dominated_by_ack16 : height_bound_with_constants pair_function_degree_bound_effective_height_bound_results fun g n M d => ack 16 (g + n + M + d + 5) := fun g n =>
  ⟨(height_bound_with_constants_property g n).1, fun M hM hd d τ hτ L _ _ i y hL hy =>
    ((height_bound_with_constants_property g n).2 M hM hd d τ hτ L i y hL hy).trans
      (add_le_add le_rfl (Nat.cast_le.2 (bounded_by_ack16 g n M d)))⟩

end bounded_height_framework.recursive_bound_theorems.effective_height_bound_results
