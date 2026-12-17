module
public import Proofs.recurrence_square_product

@[expose] public section

namespace valuation_height_bounds_4

private theorem sum_of_squares_is_quadratic_sequence_property (M : ℕ) (x : ℤ) :
    quadratic_sequence_property M x (fun i => (x + i) ^ 2) := by
  refine ⟨fun i _ => ⟨x + i, by ring⟩, ?_, fun i _ => ?_⟩
  · push_cast; ring
  · push_cast; ring

private theorem consecutive_squares_difference_implies_eq (x c : ℤ) (h : (1 + c) ^ 2 - c ^ 2 = 2 * x + 1) : c = x := by
  nlinarith

theorem recurrence_implies_square_characterization_valuation_height_bounds_5_3 : recurrence_implies_square_characterization_valuation_height_bounds_5_2 := by
  intro M₁ hM₁ M hM x y
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨fun i => (x + i) ^ 2, sum_of_squares_is_quadratic_sequence_property M x, by simp⟩
  · rintro ⟨u, ⟨hsq, h1, h2⟩, rfl⟩
    have hM1 : M₁ ≤ M := le_trans (le_max_left _ _) hM
    have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM
    classical
    let r : ℕ → ℤ := fun i => if h : i < M then (hsq i h).choose else 0
    have hr : ∀ i, i < M → u i = r i ^ 2 := by
      intro i hi
      simp only [r, hi, ↓reduceDIte, sq]
      exact (hsq i hi).choose_spec
    obtain ⟨c, hc⟩ := hM₁ M hM1 r (fun i hi => by
      rw [← hr i (by omega), ← hr (i + 1) (by omega), ← hr (i + 2) hi]
      exact h2 i hi)
    have h0 : u 0 = c ^ 2 := by
      rw [hr 0 (by omega), hc 0 (by omega)]; simp
    have h_coeff_eq_11 : u 1 = (1 + c) ^ 2 := by
      rw [hr 1 (by omega), hc 1 (by omega)]; simp
    have hcx : c = x := consecutive_squares_difference_implies_eq x c (by rw [← h0, ← h_coeff_eq_11]; exact h1)
    rw [h0, hcx]

end valuation_height_bounds_4
