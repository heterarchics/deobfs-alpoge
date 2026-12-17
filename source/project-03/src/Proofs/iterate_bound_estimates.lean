import Proofs.fast_growing_iterate_bounds

namespace bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation

open bounded_height_framework.V.algebraic_independence_bounding

abbrev iterate_bound_prop_iterated_operation_bounds (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ) : Prop := ∀ ⦃n x⦄, x ≤ H^[n] b → F x ≤ H^[n + c] b

abbrev binary_fun_bounded_by_iterate (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y⦄, x ≤ H^[n] b → y ≤ H^[n] b → F x y ≤ H^[n + c] b

abbrev ternary_fun_bounded_by_iterate (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y z⦄, x ≤ H^[n] b → y ≤ H^[n] b → z ≤ H^[n] b → F x y z ≤ H^[n + c] b

abbrev quaternary_fun_bounded_by_iterate (H : ℕ → ℕ) (b c : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃n x y z u⦄, x ≤ H^[n] b → y ≤ H^[n] b → z ≤ H^[n] b → u ≤ H^[n] b → F x y z u ≤ H^[n + c] b

variable {H F : ℕ → ℕ} {b n x y m : ℕ}

theorem norm_sub_le_of_le_padic_norm_bounds_and_embeddings (hx : x ≤ m) : x - y ≤ m := (Nat.sub_le _ _).trans hx

theorem div_le_of_le (hx : x ≤ m) : x / y ≤ m := (Nat.div_le_self _ _).trans hx

variable (h : good_function_structure_probabilistic_independence_bounds H)
include h

theorem iterate_ge_thousand (hx : x ≤ 1000) (hn : 2 ≤ n) : x ≤ H^[n] b := h.up (hx.trans (h.thousand_le_double_iterate b)) hn

theorem norm_finset_sum_le_padic_norm_bounds_and_embeddings (c : ℕ) (hm : m ≤ H^[n] b) (hF : ∀ i, i ≤ H^[n] b → F i ≤ H^[n + c] b) :
    ∑ i ∈ Finset.range m, F i ≤ H^[n + c + 1] b := by
  have := Finset.sum_le_card_nsmul _ F _ fun i hi => hF i ((Finset.mem_range.1 hi).le.trans hm)
  rw [Finset.card_range, smul_eq_mul] at this
  exact this.trans (h.dual_scalar_mul_le (h.up hm (Nat.le_add_right _ _)) le_rfl)

theorem pointwise_bound_implies_binary_bound (hF : ∀ t, F t ≤ H t) : iterate_bound_prop_iterated_operation_bounds H b 1 F := fun _ _ hx => (hF _).trans (h.apply_G_le_next_iterate hx)

end bounded_height_framework.recursive_bound_theorems.approximation_condition_weighted_triple_approximation
