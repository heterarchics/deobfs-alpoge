module
public import Proofs.bivariate_counting_estimate

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

private theorem periodic_sum_decomposition (m k : ℕ) (g : ℕ → ℝ)
    (hg : ∀ j i, g (m * j + i) = g i) :
    ∑ i ∈ Finset.range (m * k), g i = k * ∑ i ∈ Finset.range m, g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [hg k]
    push_cast
    ring

private theorem mod_linear_congruence (m j i : ℕ) : ((m * j + i : ℕ) : ℤ) ≡ i [ZMOD m] :=
  Int.modEq_iff_dvd.2 ⟨-(j : ℤ), by push_cast; ring⟩

theorem periodic_sum_factorization_main_theorem : moebius_function_bounds := by
  intro m k l φ hφ
  have inner (a : ℤ) : ∑ b ∈ Finset.range (m * l), φ a b = l * ∑ b ∈ Finset.range m, φ a b :=
    periodic_sum_decomposition m l (fun b => φ a b)
      fun j i => hφ _ _ _ _ rfl (mod_linear_congruence m j i)
  simp only [inner, ← Finset.mul_sum]
  rw [periodic_sum_decomposition m k (fun a => ∑ b ∈ Finset.range m, φ a b)
    fun j i => Finset.sum_congr rfl fun b _ => hφ _ _ _ _ (mod_linear_congruence m j i) rfl]
  ring

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
