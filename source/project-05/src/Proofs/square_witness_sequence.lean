module

public import Proofs.recurrence_square_product

@[expose] public section

namespace valuation_height_bounds_4

private lemma square_witness_from_iff {M : ℕ}
    (hM : ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, quadratic_sequence_property M x u ∧ u 0 = y) (x : ℤ) :
    ∃ u : ℕ → ℤ, quadratic_sequence_property M x u ∧ u 0 = x ^ 2 :=
  (hM x (x ^ 2)).1 rfl

private lemma square_witness_forward {M : ℕ}
    (hM : ∀ x y : ℤ, y = x ^ 2 ↔ ∃ u : ℕ → ℤ, quadratic_sequence_property M x u ∧ u 0 = y) {x : ℤ}
    {u : ℕ → ℤ} (hu : quadratic_sequence_property M x u) : u 0 = x ^ 2 :=
  (hM x (u 0)).2 ⟨u, hu, rfl⟩

theorem main_result_117 : square_implies_product_characterization_valuation_height_bounds_5_2 := by
  intro M₀ h_continuous_bound
  have hM := h_continuous_bound M₀ le_rfl
  intro x y z
  constructor
  · rintro rfl
    obtain ⟨u, hu, hu0⟩ := square_witness_from_iff hM (x + y)
    obtain ⟨v, boolean_component_weight, cons_le_sum_pairs⟩ := square_witness_from_iff hM x
    obtain ⟨w, hw, hw0⟩ := square_witness_from_iff hM y
    exact ⟨u, v, w, hu, boolean_component_weight, hw, by rw [hu0, cons_le_sum_pairs, hw0]; ring⟩
  · rintro ⟨u, v, w, hu, boolean_component_weight, hw, h⟩
    rw [square_witness_forward hM hu,
      square_witness_forward hM boolean_component_weight,
      square_witness_forward hM hw] at h
    have h2 : 2 * (x * y) = 2 * z := by linear_combination h
    exact mul_left_cancel₀ two_ne_zero h2

end valuation_height_bounds_4
