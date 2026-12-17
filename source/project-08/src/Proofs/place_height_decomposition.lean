module
public import Proofs.log_height_valuation

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_valuation_decomposition

open NumberField Real Module

private theorem finite_place_natural_bound {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (n : ℕ) : w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (f := fun x : F => w x) (by simp) (by simp)
    (fun x y => w.add_le x y)

private theorem sum_log_plus_finite_places_zero {F : Type} [Field F] [NumberField F] (n : ℕ) :
    ∑ᶠ w : FinitePlace F, log⁺ (w (n : F)) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun w => (posLog_eq_zero_iff _).mpr ?_
  rw [abs_of_nonneg (apply_nonneg w _)]
  exact finite_place_natural_bound w n

private theorem infinite_place_sum_equals_degree_log {F : Type} [Field F] [NumberField F] {n : ℕ}
    (hn : 0 < n) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w (n : F)) = finrank ℚ F * log n := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [Nat.abs_cast]
    exact_mod_cast hn
  simp_rw [InfinitePlace.map_natCast, posLog_eq_log h1, ← Finset.sum_mul]
  rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum]

theorem log_height_of_rational_integer_2 : log_height_of_rational_integer := by
  intro F _ _ n hn
  rw [NumberField.logHeight₁_eq, infinite_place_sum_equals_degree_log hn,
    sum_log_plus_finite_places_zero, add_zero]

end bounded_height_framework.height_valuation_decomposition
