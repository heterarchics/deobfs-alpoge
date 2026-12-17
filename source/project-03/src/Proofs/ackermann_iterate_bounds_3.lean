import Proofs.iterate_bound_structure
import Proofs.ackermann_iterate_growth_bounds
import Proofs.height_bound_roth_theorem
import Proofs.weighted_homogeneous_euler
import Proofs.algebraic_independence_lift_bounds
import Proofs.height_bound_lift_frames
import Proofs.injective_rename_bounds
import Proofs.poly_coeff_height_bounds
import Proofs.iterate_transcendence_main
import Proofs.monotone_degree_height

namespace bounded_height_framework.recursive_bound_theorems.ackermann_iterate_bounds
open bounded_height_framework.gaussian_theta_transformations bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data bounded_height_framework.gaussian_theta_transformations.simultaneous_vanishing_lift bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation bounded_height_framework.recursive_bound_theorems.effective_height_bound_results matrix_quadratic_forms

theorem growth_condition_monotone_ackermann_iterate_bounds_3 {e e' : ℕ → ℕ} (h : height_bound_multivariable e e) (le : ∀ g, e g ≤ e' g) : height_bound_multivariable e' e' :=
  fun g σ ν _ _ _ _ ρ h₁ h₂ F _ _ h₃ x v h₄ => (h g σ ν ρ h₁ h₂ F h₃ x v h₄).imp
    (fun ⟨H, h₀, hB, hH⟩ => ⟨H, h₀, ⟨hB.1.trans (le g), hB.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, hH⟩)
    fun k a b ha hb => (k a b ha hb).trans (add_le_add le_rfl (Nat.cast_le.2 (le g)))

theorem bounded_by_iterated_ack4 {K : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds K) (g : ℕ) : V.height_bound_roth_theorem.error_schedule_g g ≤ K^[99 ^ 1] g :=
  have a : 10 ^ 8 * (g + 1) ^ 3 ≤ K^[5] g := h.dual_scalar_mul_le (h.up ((by norm_num : 10 ^ 8 ≤ 10 ^ 9).trans (h.billion_le_triple_iterate g))
    (by omega)) (h.two_pow_q_le_C (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.le_iterate_self 2 g) (iterate_ge_thousand h (by omega) le_rfl))
      (iterate_ge_thousand h (by omega) (by omega)))
  h.up (h.two_pow_le_next_iterate (h.two_pow_le_next_iterate (h.two_pow_le_next_iterate (h.two_pow_le_next_iterate (h.two_pow_le_next_iterate a))))) (by omega)

theorem transformed_growth_property {K : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds K) : lift_chain_structure (iterated_99_composition K) shift_difference_property := fun G hG =>
  have L : ∀ i, Lift K^[99 ^ i] K^[99 ^ (i + 1)] := fun i => h.lift_from_iterate_dominates i fun _ => le_rfl
  diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds.mono_implies diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds.monotonicity_of_height_bound V.height_bound_system.vanishing_on_nonbranch_image _ _
    (h.lift_from_iterate_dominates 2 fun b => (h.pow_99_iterate_bounded_by_f_omega (by norm_num) b).trans (hG b))
    (weighted_family.lift_implies_property_b_height_bounds_transfer_2 _ _ (L 1) (lift_preserves_height_bound_algebraic_independence_bounding_3 _ _ (L 0)) (growth_condition_monotone_ackermann_iterate_bounds_3 V.height_bound_roth_theorem.height_bound_specific_growth_height_bound_roth_theorem.1 (bounded_by_iterated_ack4 h)))
    (constructible_set_conclusion_bundle.implication_chain_step_3_instance _ _ (L 1)) (constructible_set_conclusion_bundle.implication_chain_step_4_holds _ _ (L 1))

theorem ackermann_bound_by_iterate_ackermann_iterate_bounds_3 {m : ℕ} (hm : 4 ≤ m) (t : ℕ) : ack m (t + 5) ≤ (ack (m + 1))^[5] t :=
  have h := ack_iterate_five_derivation_bound hm
  ack_iterate_bound_step hm (pointwise_bound_implies_binary_bound h (fun t => Function.id_le_iterate_of_id_le (fun s => (lt_ack_right m s).le) 4 (ack m t))
    (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.le_iterate_self 2 t) (iterate_ge_thousand h (by omega) le_rfl))) (by omega)

theorem ackermann_13_iterate_bound : good_bound_structure_ackermann_iterate_bounds_3 (ack 13)^[5] := by
  have h := ack_iterate_five_derivation_bound (show 4 ≤ 12 by omega)
  have threshold_power : ∀ {F : ℕ → ℕ} {m : ℕ} (b : ℕ), m ≤ 12 → (∀ t, F t ≤ (ack m)^[5] t) → iterate_bound_prop_iterated_operation_bounds (ack 12)^[5] b 4 F :=
    fun b hm hF _ _ hx => h.up (pointwise_bound_implies_binary_bound h (fun t => (hF t).trans (ack_iterate_monotone_in_m hm 5 t)) hx) (by omega)
  have le : ∀ {t b : ℕ}, t ≤ b → t ≤ ((ack 12)^[5])^[0] b := id
  refine ⟨ack_iterate_five_derivation_bound (by omega), fun G hG => transformed_growth_property h G fun b =>
    (iterate_bound_for_dominated_function (by omega) (fun _ => le_rfl) b).trans
      (hG b), fun b => (opaque_fn_bounded_by_ack10_iterate5 b).trans (ack_iterate_monotone_in_m (by omega) 5 b), fun i j k => ?_, fun g n M => ?_,
    fun i j k => ?_⟩
  · exact ack_iterate_bound_step (by omega) (five_fn_composite_bound_n_plus_3110 h (threshold_power _ (by omega) E_bounded_by_ack5_iterate5)
      (threshold_power _ (by omega) opaque_fn_bounded_by_ack10_iterate5)
      (threshold_power _ (by omega) (iterate_bound_for_dominated_function (m := 11) (by omega) (iterate_bound_for_dominated_function (by omega) opaque_fn_bounded_by_ack10_iterate5)))
      (threshold_power _ (by omega) opaque_fn_bounded_by_ack10_iterate5) (le (by omega)) (le (by omega)) (le (by omega))) (by omega)
  · exact ack_iterate_bound_step (by omega) (ternary_operation_one_iterated_bound h (n := 2 + 1) (h.up (le (by omega)) (by omega))
      (h.up (le (by omega)) (by omega))
      (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.up (le (by omega)) (by omega)) (iterate_ge_thousand h (by omega) le_rfl))) (by omega)
  · exact ack_iterate_bound_step (by omega) (slope_one_var_iterated_bound_4992 h (fun _ _ _ hx hy => h.up (binary_op3_iterated_bound_49 h hx hy) (by omega))
      (le (by omega))) (by omega)

theorem iterate_growth_ack_bound {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (i b : ℕ) :
    iterated_99_composition^[i] G b ≤ (ack (m + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih => rw [Function.iterate_succ_apply']; exact iterate_bound_for_dominated_function (m := m + i) (by omega) ih b

theorem ackermann_23_witness_bound (S : single_map_equivalence_data.main_theorem_structure_entropy_axioms_and_sumset_bounds) {M₃ : ℕ → ℕ → ℕ}
    (hA : base_lift_conditions M₃) : height_bound_property_admissible_structure_main_existence_3 (composed_bound_function_ackermann_iterate_bounds_3 M₃) fun g n M d => ack 23 (g + n + M + d + 5) := fun g n => by
  have h := sixth_iterate_bound_main ackermann_13_iterate_bound S hA g n
  refine ⟨h.1, fun M hM hd τ hτ L _ _ i y hy => (h.2 M hM hd τ hτ L i y hy).trans (add_le_add le_rfl (Nat.cast_le.2 ?_))⟩
  beta_reduce
  rw [Nat.add_comm _ 5]
  exact (iterate_growth_ack_bound (m := 16) (by omega) (iterate_growth_ack_bound (m := 13) (by omega) (fun _ => le_rfl) 3) 6 _).trans
    (iterate_ack_bound_algebraic_independence_bounding 22 5 _)

theorem composed_bound_iterated_2000_times {H : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds H) {M₃ : ℕ → ℕ → ℕ} (hM : ∀ g n, M₃ g n ≤ H (g + n)) (g n : ℕ) :
    composed_bound_function_ackermann_iterate_bounds_3 M₃ g n ≤ H^[2000] (g + n) := by
  have m : ∀ {k x y : ℕ}, x ≤ H^[k] (g + n) → y ≤ H^[k] (g + n) → M₃ x y ≤ H^[k + 1 + 1] (g + n) := fun hx hy =>
    (hM _ _).trans (h.apply_G_le_next_iterate (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings hx hy))
  have hg : max g 2 ≤ H^[2] (g + n) := max_le (h.up (i := 0) (Nat.le_add_right g n) (by omega))
    (iterate_ge_thousand h (by omega) le_rfl)
  have hn : n ≤ H^[0] (g + n) := Nat.le_add_left n g
  unfold composed_bound_function_ackermann_iterate_bounds_3 single_map_equivalence_data.to_fin_n bounding_function_admissible_structure_main_existence aux_bound_g_n
  generalize max g 2 = k at hg
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact iterate_ge_thousand h (by decide) (by omega) | apply m
    | apply binary_op1_iterate_bound h | apply unary_op9_iterated_bound_202 h | apply h.norm_add_le_of_le_padic_norm_bounds_and_embeddings | apply h.dual_scalar_mul_le | apply h.two_pow_q_le_C

theorem iterate_bound_ack6_to_ack9 {M₃ : ℕ → ℕ → ℕ} (hM : ∀ g n, M₃ g n ≤ ack 6 (g + n + 5)) (g n : ℕ) :
    composed_bound_function_ackermann_iterate_bounds_3 M₃ g n ≤ ack 9 (g + n + 5) := by
  rw [Nat.add_comm _ 5]
  exact (ack_iterate_bound_step (m := 7) (by omega) (composed_bound_iterated_2000_times (ack_iterate_five_derivation_bound (by omega))
    (fun g n => (hM g n).trans (ackermann_bound_by_iterate_ackermann_iterate_bounds_3 (m := 6) (by omega) _)) g n) (by omega)).trans (iterate_ack_bound_algebraic_independence_bounding 8 5 _)

end bounded_height_framework.recursive_bound_theorems.ackermann_iterate_bounds
