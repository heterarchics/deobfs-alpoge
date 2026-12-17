import Proofs.height_bound_statements_2

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development

open Module

namespace final_proposition

theorem x_lt_card_bound {F τ : Type} [Field F] [Fintype τ] {q : ℕ} (z : τ → F) (y : Fin q → τ → F)
    (hind : LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F)) : q < Fintype.card τ := by
  have h := hind.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

theorem iterate_bound_sum_product {x c d A q m n : ℝ} (hd : 0 ≤ d) (hA : q / m * A ≤ 8 * (n + 1) ^ 3) :
    x + q / m * (c + d * A) ≤ x + q / m * c + 8 * (n + 1) ^ 3 * d := by
  have : q / m * (c + d * A) = q / m * c + d * (q / m * A) := by ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hA hd]

end final_proposition

theorem main_result_46 : final_proposition := by
  intro h_nonzero_degree_zero algebraic_input h_intro_56 h_range_membership n ι τ F _ _ _ Λ ρ s z q y hcard hm hW hΛ h_main_9 htan hind
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have h0 := h_nonzero_degree_zero F τ Λ z y
    have hd : (0 : ℝ) ≤ 8 * (n + 1) ^ 3 * finrank ℚ F := by positivity
    simp only [Nat.cast_zero, zero_add, zero_mul, zero_div]
    linarith
  · obtain ⟨N₀, hN⟩ := algebraic_input F ι τ n Λ ρ s z q y hq hcard hm hW hΛ h_main_9 htan hind
    have hlim := h_intro_56 q s.k s.m N₀ _ _ _ _ s.pos hN
    have ext_implies_cohomological_dimension_growth_bound : q ≤ n := by have := final_proposition.x_lt_card_bound z y hind; omega
    have hC := h_range_membership n q s.m s.pos ext_implies_cohomological_dimension_growth_bound hm
    exact hlim.trans (final_proposition.iterate_bound_sum_product (by positivity) hC)

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development
