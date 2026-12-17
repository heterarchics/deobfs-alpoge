module
public import Proofs.resultant_height_bounds_3
public import Proofs.coeff_product_linear_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Polynomial

theorem max_ab_power_bound_via_K_product {K : ℕ → ℕ → ℕ → ℕ} (hK : resultant_height_bound_variant K) (W n : ℕ)
    {s : Finset ℕ} (hs : s ⊆ Finset.range W) {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) :
    max (a : ℝ) (b : ℝ) ^ ((s.card : ℝ) - 2 - 1 / ((n : ℝ) + 1)) ≤
      (K s.card (W ^ s.card) n : ℝ) * (radical_diophantine_approximation_height_bounds (∏ t ∈ s, (a + t * b)) : ℝ) := by
  have hcop : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have hcast : (∏ t ∈ s, ((a : ℤ) + (t : ℤ) * (b : ℤ))) = ((∏ t ∈ s, (a + t * b) : ℕ) : ℤ) := by
    push_cast; rfl
  have hpos : 0 < ∏ t ∈ s, (a + t * b) :=
    Finset.prod_pos fun t _ => lt_of_lt_of_le ha (Nat.le_add_right _ _)
  have kernel_nonzero : homogenized_polynomial_value (∏ t ∈ s, (X + C (t : ℤ))) a b ≠ 0 := by
    rw [resultant_product_linear_factors, hcast]
    exact_mod_cast hpos.ne'
  have h := hK _ (product_linear_factors_separable s) (W ^ s.card) n (coeff_product_linear_factors_bound hs) a b hcop kernel_nonzero
  rw [product_linear_factors_nat_degree, resultant_product_linear_factors, hcast, Int.natAbs_natCast] at h
  simpa using h

end valuation_height_bounds_4
