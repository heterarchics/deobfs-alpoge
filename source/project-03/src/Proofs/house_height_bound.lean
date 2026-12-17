module
public import Proofs.quadratic_field_height_bounds_5

@[expose] public section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open NumberField Height Finset

private lemma place_bounded_by_mul_height {K : Type} [Field K] [NumberField K] (x : K)
    (w : InfinitePlace K) : w x ≤ mulHeight₁ x := by
  classical
  have h_prod_bound_2 : 1 ≤ ∏ v ∈ univ.erase w, max (v x) 1 ^ v.mult :=
    one_le_prod₀ fun v _ ↦ one_le_pow₀ (le_max_right _ _)
  calc w x ≤ max (w x) 1 := le_max_left _ _
    _ ≤ max (w x) 1 ^ w.mult := le_self_pow₀ (le_max_right _ _) w.mult_ne_zero
    _ ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult := by
      rw [← mul_prod_erase univ _ (mem_univ w)]
      exact le_mul_of_one_le_right (by positivity) h_prod_bound_2
    _ ≤ mulHeight₁ x := by
      rw [NumberField.mulHeight₁_eq]
      exact le_mul_of_one_le_right (prod_nonneg fun v _ ↦ by positivity)
        (one_le_finprod fun _ ↦ le_max_right _ _)

private lemma house_le_mul_height {K : Type} [Field K] [NumberField K] (x : K) :
    house x ≤ mulHeight₁ x := by
  obtain ⟨φ, -, hφ⟩ := exists_mem_eq_sup' univ_nonempty (fun φ : K →+* ℂ ↦ ‖φ x‖₊)
  rw [house_eq_sup', hφ, coe_nnnorm, ← InfinitePlace.apply]
  exact place_bounded_by_mul_height x _

theorem main_height_theorem_quadratic_field_height_bounds : house_and_integral_denominator_bound := by
  intro K _ _ x
  obtain ⟨D, hD, hle, hint⟩ := exists_nat_le_mulHeight₁ x
  exact ⟨house_le_mul_height x, D, Nat.pos_of_ne_zero hD, hint, hle⟩

end valuation_height_bounds_3.quadratic_field_height_bounds
