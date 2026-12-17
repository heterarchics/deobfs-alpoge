module
public import Proofs.multiplicative_bound_composition
public import Proofs.transcendence_basis_finite_dim_2
public import Proofs.trace_independence_bound_2

@[expose] public section

namespace bounded_height_framework_2.distance_completeness

open implication_a_to_c in
theorem implication_a_to_c_via_trace : implication_a_to_c := by
  intro hden pred_trace k K ι _ _ _ _ _ n τ b hτ hfg
  have : FiniteDimensional (IntermediateField.adjoin k (Set.range τ)) K :=
    transcendence_basis_fg_finite_dim hτ hfg
  set d := Module.finrank (IntermediateField.adjoin k (Set.range τ)) K
  let β := Module.finBasis (IntermediateField.adjoin k (Set.range τ)) K
  let b' : ι ⊕ Fin d ⊕ Unit → K := Sum.elim b (Sum.elim (fun a => (β a : K)) fun _ => 1)
  obtain ⟨q, c, zero_character_bounded_denominator, h_rename_ring_hom⟩ := hden k K (ι ⊕ Fin d ⊕ Unit) n τ b' hτ
  have hq : valuation_bound_property_valuation_wronskian_derivation_main k τ c (MvPolynomial.aeval τ q) := by
    simpa [b'] using h_rename_ring_hom (Sum.inr (Sum.inr ()))
  have hqb : ∀ i, valuation_bound_property_valuation_wronskian_derivation_main k τ c (MvPolynomial.aeval τ q * b i) := fun i => by
    simpa [b'] using h_rename_ring_hom (Sum.inl i)
  have coeff_zero_cond : ∀ a, valuation_bound_property_valuation_wronskian_derivation_main k τ c (MvPolynomial.aeval τ q * β a) := fun a => by
    simpa [b'] using h_rename_ring_hom (Sum.inr (Sum.inl a))
  have hs0 : MvPolynomial.aeval τ q ≠ 0 := fun h => zero_character_bounded_denominator (hτ.1.eq_zero_of_aeval_eq_zero q h)
  refine ⟨d * (c + 1) ^ n, fun e N f hf hfb => ?_⟩
  have every_mv_polynomial_is_bounded : ∀ j a, valuation_bound_property_valuation_wronskian_derivation_main k τ (c * (e + 1))
      (MvPolynomial.aeval τ q ^ (e + 1) * f j * β a) := fun j a =>
    multiplicative_bound_composition hq hqb (coeff_zero_cond a) (hfb j)
  choose Q h_aeval_bound_2 trace_bound using fun j a => pred_trace k K n (c * (e + 1)) τ _ hτ.1 (every_mv_polynomial_is_bounded j a)
  have hN := trace_linear_independence_bound β (pow_ne_zero (e + 1) hs0) hf Q h_aeval_bound_2 trace_bound
  calc N ≤ d * (c * (e + 1) + 1) ^ n := hN
    _ ≤ d * ((c + 1) * (e + 1)) ^ n := by
        gcongr
        nlinarith
    _ = d * (c + 1) ^ n * (e + 1) ^ n := by rw [mul_pow, mul_assoc]

end bounded_height_framework_2.distance_completeness
