module
public import Proofs.resultant_bezout_bounds

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial

namespace sylvester_coefficient_bound

theorem sylvester_coeff_bound (f g : ℤ[X]) (m n B : ℕ) (hf : ∀ i, |f.coeff i| ≤ (B : ℤ))
    (hg : ∀ i, |g.coeff i| ≤ (B : ℤ)) (i j : Fin (m + n)) : |f.sylvester g m n i j| ≤ (B : ℤ) := by
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hg _
    · simp
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hf _
    · simp

end sylvester_coefficient_bound

theorem sylvester_bound_wrapper : sylvester_coefficient_bound := by
  intro f g m n B _ _ hf hg
  have h := Matrix.det_le (abv := AbsoluteValue.abs)
    (sylvester_coefficient_bound.sylvester_coeff_bound f g m n B hf hg)
  rw [Fintype.card_fin, nsmul_eq_mul] at h
  rw [Polynomial.resultant]
  push_cast
  simpa using h

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
