import Proofs.positive_real_measurability

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding.finite_sum_measurable

variable {α : Type} [has_nat_size α]

theorem map_nat_indexed {f : α × ℕ → ℕ} {n : α → ℕ} (hf : admissible_growth f) (hn : admissible_growth n) :
    admissible_growth fun a => ∑ s ∈ Finset.range (n a), f (a, s) := by
  obtain ⟨B, c, m, b⟩ := hf
  have auxiliary_expr_a23 := admissible_growth.computable_nat_implies c
  refine admissible_growth.weight_dominate (g := fun a => n a * B (sz a + n a)) (by fun_prop) fun a => ?_
  refine (Finset.sum_le_card_nsmul _ _ (B (sz a + n a)) fun s hs => (b (a, s)).trans (m ?_)).trans (by simp)
  exact Nat.add_le_add_left (Finset.mem_range.1 hs).le _

theorem real_sum_measurable {f : α × ℕ → ℝ} {n : α → ℕ} (hf : admissible_growth f) (hn : admissible_growth n) :
    admissible_growth fun a => ∑ s ∈ Finset.range (n a), f (a, s) :=
  (map_nat_indexed hf.size hn).nat_coe_real.of_abs_le_dominated fun a => (Finset.abs_sum_le_sum_abs _ _).trans (by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun s _ => abs_le_size_real _)

end bounded_height_framework.algebraic_independence_bounding.finite_sum_measurable
