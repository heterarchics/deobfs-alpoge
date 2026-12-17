module
public import Proofs.radical_abc_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

private theorem no_periodic_agreement_beyond_bound {K : ℝ} (hK : radical_coincidence_bound K) {x y : ℕ}
    (hx : 0 < x) (hxy : x < y) (h : ∀ i ≤ ⌈K ^ 2⌉₊ + 2, radical_diophantine_approximation_height_bounds (x + i) = radical_diophantine_approximation_height_bounds (y + i)) :
    False := by
  have hy := hK (x + ⌈K ^ 2⌉₊) (y + ⌈K ^ 2⌉₊) (by omega) (by omega) fun i hi => by
    rw [add_assoc, add_assoc]
    exact h _ (by omega)
  have hceil := Nat.le_ceil (K ^ 2)
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hx.trans hxy
  push_cast at hy
  linarith

theorem existence_implies_conclusion_main : radical_coincidence_implies_distinguishing_power := by
  rintro ⟨K, hK⟩
  refine ⟨⌈K ^ 2⌉₊ + 2, fun x y hx hy h => ?_⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact (no_periodic_agreement_beyond_bound hK hx hlt h).elim
  · rfl
  · exact (no_periodic_agreement_beyond_bound hK hy hgt fun i hi => (h i hi).symm).elim

end valuation_height_bounds_4
