module

public import Proofs.torsion_height_diophantine

@[expose] public section

namespace valuation_height_bounds_4.diophantine_approximation_and_torsion

open diophantine_approximation_height_bounds IsDedekindDomain NumberField WeierstrassCurve

private theorem valuation_int_le_one_valuation_height_bounds_5 (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) ≤ 1 := by
  simpa using v.valuation_le_one (K := ℚ) (n : 𝓞 ℚ)

private theorem valuation_satisfies_weierstrass_condition (v : HeightOneSpectrum (𝓞 ℚ)) (W : WeierstrassCurve ℤ) :
    minimal_at_v v (W.baseChange ℚ) := by
  simp only [minimal_at_v, valuation_le_exp_neg_n, Nat.cast_zero, neg_zero, WithZero.exp_zero]
  exact ⟨valuation_int_le_one_valuation_height_bounds_5 v _, valuation_int_le_one_valuation_height_bounds_5 v _,
    valuation_int_le_one_valuation_height_bounds_5 v _, valuation_int_le_one_valuation_height_bounds_5 v _, valuation_int_le_one_valuation_height_bounds_5 v _⟩

private theorem coprime_implies_unit_valuation (v : HeightOneSpectrum (𝓞 ℚ)) {a b : ℤ}
    (h : IsCoprime a b) : v.valuation ℚ (a : ℚ) = 1 ∨ v.valuation ℚ (b : ℚ) = 1 := by
  obtain ⟨x, y, hxy⟩ := h
  have hq : (x : ℚ) * a + y * b = 1 := by exact_mod_cast hxy
  by_contra kernel_nonzero
  rw [not_or] at kernel_nonzero
  have ha := lt_of_le_of_ne (valuation_int_le_one_valuation_height_bounds_5 v a) kernel_nonzero.1
  have hb := lt_of_le_of_ne (valuation_int_le_one_valuation_height_bounds_5 v b) kernel_nonzero.2
  have hlt : v.valuation ℚ ((x : ℚ) * a + y * b) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_of_le_one_left' (valuation_int_le_one_valuation_height_bounds_5 v x)).trans_lt ha
    · exact (mul_le_of_le_one_left' (valuation_int_le_one_valuation_height_bounds_5 v y)).trans_lt hb
  rw [hq, map_one] at hlt
  exact lt_irrefl _ hlt

theorem valuation_bound_implies_coprime_vanishing_diophantine_approximation_and_torsion_2 : valuation_bound_implies_coprime_vanishing_diophantine_approximation_and_torsion_3 := by
  intro hunit W hΔ hcop
  have delta_ne_zero_5 : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have exp_nilpotent_intertiner (v : HeightOneSpectrum (𝓞 ℚ)) : kodaira_type_indicator v (W.baseChange ℚ) ≠ 2 := by
    have := hunit ℚ v _ delta_ne_zero_5 (valuation_satisfies_weierstrass_condition v W) (by
      simpa [baseChange, map_Δ, map_c₄] using coprime_implies_unit_valuation v hcop)
    omega
  simp [curve_conductor_height, exp_nilpotent_intertiner]

end valuation_height_bounds_4.diophantine_approximation_and_torsion
