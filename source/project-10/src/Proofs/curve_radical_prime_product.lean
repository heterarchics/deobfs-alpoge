module
public import Proofs.valuation_height_conjectures

@[expose] public section

namespace valuation_height_bounds_4

private theorem radical_equals_prime_product (W : WeierstrassCurve ℤ)
    (h : IsCoprime W.Δ W.c₄) : curve_radical_bound W = ∏ q ∈ W.Δ.natAbs.primeFactors, q := by
  unfold curve_radical_bound discriminant_radical_bound_valuation_height_bounds_5
  refine Finset.prod_congr rfl fun q hq => ?_
  obtain ⟨hprime, hdvd, -⟩ := Nat.mem_primeFactors.mp hq
  have hnot : ¬ (q : ℤ) ∣ W.c₄ := fun hc => by
    have hunit : IsUnit (q : ℤ) := h.isUnit_of_dvd' (Int.natCast_dvd.mpr hdvd) hc
    have house_one_le_one_house_function_and_theta_polynomials : q = 1 := by simpa using Int.isUnit_iff_natAbs_eq.mp hunit
    exact hprime.one_lt.ne' house_one_le_one_house_function_and_theta_polynomials
  simp [hnot]

theorem main_result_conjecture_b : conjecture_b_valuation_height_bounds_5 := by
  intro h_intro_var_33 K hK h_abc_inequality W p hΔ hcop hN hp h_extra_26
  have h_nilpotent_2 : 3 ^ 350 * K ^ 7 ≤ curve_radical_bound W := by
    rwa [radical_equals_prime_product W hcop]
  obtain ⟨e, ⟨hinj, hrange⟩, h_extra_33⟩ := h_intro_var_33.2 K hK h_abc_inequality W p hΔ hcop h_nilpotent_2 hp h_extra_26
  refine ⟨e, hinj, hrange, fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := h_extra_33 g
  refine ⟨σ.toRingEquiv, fun v => ?_⟩
  rw [← hσ v]
  rfl

end valuation_height_bounds_4
