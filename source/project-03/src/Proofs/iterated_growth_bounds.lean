module
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

private theorem card_bound_unconditional {γ : Type*} {n : ℕ} (H : Finite γ → Nat.card γ ≤ n) : Nat.card γ ≤ n := by
  rcases finite_or_infinite γ with hγ | hγ
  · exact H hγ
  · rw [Nat.card_eq_zero_of_infinite]; exact Nat.zero_le n

end bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds
variable {G f : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ}
include h

theorem weight_dominate (i : ℕ) (hx : x ≤ b) : x ≤ G^[i] b := hx.trans (h.le_iterate_self i b)

theorem iterate_composition_bound_fast_growing_iterate_bounds_2 {j : ℕ} (hx : x ≤ G^[j] (G^[i] b)) : x ≤ G^[j + i] b :=
  h.up (by rwa [Function.iterate_add_apply]) le_rfl

theorem lam_ge_1 : 1 ≤ G^[i + 1] b := by have := h.iterate_G_sum_bound (i + 1) b; omega

theorem iterate_bound_1000 (hx : x ≤ 1000) : x ≤ G^[i + 2] b := h.up (hx.trans (h.thousand_le_double_iterate b)) (by omega)

theorem iterate_succ_strict_growth (hx : x ≤ G^[i] b) : x + 1 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; have := h.g_lower_bound_linear (G^[i] b); omega

theorem norm_sub_le_of_le_padic_norm_bounds_and_embeddings (hx : x ≤ G^[i] b) : x - y ≤ G^[i] b := h.up ((Nat.sub_le x y).trans hx) le_rfl

theorem norm_finset_sum_le_padic_norm_bounds_and_embeddings {α : Type*} {s : Finset α} {u : α → ℕ} (hs : s.card ≤ G^[i] b) (hu : ∀ a ∈ s, u a ≤ G^[i] b) :
    ∑ a ∈ s, u a ≤ G^[i + 1] b := by
  refine (Finset.sum_le_card_nsmul s u _ hu).trans ?_
  rw [smul_eq_mul]
  exact h.dual_scalar_mul_le hs le_rfl

theorem range_card_le_iterated_growth {n : ℕ} (hn : n ≤ G^[i] b) : (Finset.range n).card ≤ G^[i] b := by
  rw [Finset.card_range]; exact h.up hn le_rfl

theorem fintype_card_le_iterated_growth {α : Type*} [Fintype α] (hα : Nat.card α ≤ G^[i] b) :
    (Finset.univ : Finset α).card ≤ G^[i] b := by
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact h.up hα le_rfl

section Card
variable {α β : Type*}

theorem fin_card_le_iterated_growth {n : ℕ} (hn : n ≤ G^[i] b) : Nat.card (Fin n) ≤ G^[i] b := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact h.up hn le_rfl

theorem unit_card_le_iterated_growth_instance : Nat.card Unit ≤ G^[i + 1] b := by
  rw [Nat.card_unique]; exact h.lam_ge_1

theorem bool_card_le_iterated_growth_instance : Nat.card Bool ≤ G^[i + 1] b := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool, Function.iterate_succ_apply']
  have := h.g_lower_bound_linear (G^[i] b); omega

theorem sum_type_card_le_iterated_growth (hα : Nat.card α ≤ G^[i] b) (hβ : Nat.card β ≤ G^[i] b) : Nat.card (α ⊕ β) ≤ G^[i + 1] b :=
  bounded_height_framework.linear_recurrence_and_polynomial_bounds.card_bound_unconditional fun _ => by
    have : Finite α := Finite.of_injective (Sum.inl : α → α ⊕ β) Sum.inl_injective
    have : Finite β := Finite.of_injective (Sum.inr : β → α ⊕ β) Sum.inr_injective
    rw [Nat.card_sum]; exact h.norm_add_le_of_le_padic_norm_bounds_and_embeddings hα hβ

theorem prod_card_le_iterated_growth (hα : Nat.card α ≤ G^[i] b) (hβ : Nat.card β ≤ G^[i] b) : Nat.card (α × β) ≤ G^[i + 1] b := by
  rw [Nat.card_prod]; exact h.dual_scalar_mul_le hα hβ

theorem pi_finite_card_le_iterated_growth [Finite α] (hα : Nat.card α ≤ G^[i] b) (hβ : Nat.card β ≤ G^[i] b) :
    Nat.card (α → β) ≤ G^[i + 1] b := by
  rw [Nat.card_fun]; exact h.two_pow_q_le_C hβ hα

theorem sigma_card_le_iterated_growth [Finite α] {γ : α → Type*} [∀ a, Finite (γ a)] (hα : Nat.card α ≤ G^[i] b)
    (hγ : ∀ a, Nat.card (γ a) ≤ G^[i] b) : Nat.card (Σ a, γ a) ≤ G^[i + 1] b := by
  have := Fintype.ofFinite α
  rw [Nat.card_sigma]; exact h.norm_finset_sum_le_padic_norm_bounds_and_embeddings (h.fintype_card_le_iterated_growth hα) fun a _ => hγ a

theorem subtype_card_le_iterated_growth [Finite α] (p : α → Prop) (hα : Nat.card α ≤ G^[i] b) :
    Nat.card {a // p a} ≤ G^[i] b :=
  h.up ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans hα) le_rfl

theorem set_card_le_iterated_growth [Finite α] (hα : Nat.card α ≤ G^[i] b) : Nat.card (Set α) ≤ G^[i + 1] b := by
  classical
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_set, ← Nat.card_eq_fintype_card]
  exact h.two_pow_le_next_iterate hα

theorem finset_card_le_iterated_growth [Finite α] (hα : Nat.card α ≤ G^[i] b) : Nat.card (Finset α) ≤ G^[i + 1] b := by
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_finset, ← Nat.card_eq_fintype_card]
  exact h.two_pow_le_next_iterate hα

theorem injective_card_le_iterated_growth [Finite β] {u : α → β} (hu : Function.Injective u) (hβ : Nat.card β ≤ G^[i] b) :
    Nat.card α ≤ G^[i] b :=
  h.up ((Nat.card_le_card_of_injective u hu).trans hβ) le_rfl

end Card

section Real
variable {r r' : ℝ}

theorem ceil_lam_upper_bound (hr : r ≤ (G^[i] b : ℕ)) : ⌈r⌉₊ ≤ G^[i] b := h.up (Nat.ceil_le.mpr hr) le_rfl

theorem real_cast_le_iterated_growth (hx : x ≤ G^[i] b) : (x : ℝ) ≤ (G^[i] b : ℕ) := Nat.cast_le.mpr (h.up hx le_rfl)

theorem iterate_bound_monotone_fast_growing_iterate_bounds_2 {j : ℕ} (hr : r ≤ (G^[i] b : ℕ)) (hij : i ≤ j) : r ≤ (G^[j] b : ℕ) :=
  hr.trans (Nat.cast_le.mpr (h.lift_iterate_monotone hij le_rfl))

theorem iterate_bound_sum (hr : r ≤ (G^[i] b : ℕ)) (hr' : r' ≤ (G^[i] b : ℕ)) : r + r' ≤ (G^[i + 1] b : ℕ) := by
  have := Nat.cast_le (α := ℝ) |>.mpr (h.norm_add_le_of_le_padic_norm_bounds_and_embeddings (le_refl (G^[i] b)) (le_refl (G^[i] b)))
  push_cast at this
  linarith

theorem iterate_bound_product (hr : r ≤ (G^[i] b : ℕ)) (hr' : r' ≤ (G^[i] b : ℕ)) (h₀ : 0 ≤ r') :
    r * r' ≤ (G^[i + 1] b : ℕ) := by
  have := Nat.cast_le (α := ℝ) |>.mpr (h.dual_scalar_mul_le (le_refl (G^[i] b)) (le_refl (G^[i] b)))
  push_cast at this
  calc r * r' ≤ (G^[i] b : ℕ) * r' := mul_le_mul_of_nonneg_right hr h₀
    _ ≤ (G^[i] b : ℕ) * (G^[i] b : ℕ) := mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg _)
    _ ≤ _ := this

end Real

end bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds
