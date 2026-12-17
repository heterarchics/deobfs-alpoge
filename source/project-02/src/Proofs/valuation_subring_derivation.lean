module
public import Proofs.transcendence_valuation_ext
public import Proofs.derivation_valuation_bound_2
public import Proofs.derivation_valuation_bounds_2
public import Proofs.valuation_minimal_element

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence

theorem existence_valuation_subring_derivation {K : Type} [Field K] [CharZero K]
    (A : Subalgebra ℚ K) (hA : A.FG) (hK : ∀ x : K, ∃ p ∈ A, ∃ q ∈ A, x = p / q) {s : K}
    (h : ¬ IsIntegral A s⁻¹) :
    ∃ (O : ValuationSubring K) (δ : Derivation ℚ K K),
      (∀ a ∈ A, a ∈ O) ∧ (∀ a ∈ A, δ a ∈ O) ∧ δ s / s ∉ O := by
  obtain ⟨n, T, q, v, R, B, e, hT, hq, hvs, h_val_pos, hR, hB, hBe, h_mu_prop_2, hunit, hAB⟩ :=
    transcendence_extension_with_valuation A hA hK h
  have h_subalgebra_le : R ≤ B := fun r hr =>
    (hB r).mpr (isIntegral_algebraMap (R := R) (A := K) (x := ⟨r, hr⟩))
  obtain ⟨d, hdR, term_kwanss, h_q_in_omega_set⟩ :=
    derivation_valuation_bound_derivations_and_power_series_independence _ T hT q hq v R B e hR h_subalgebra_le hBe h_mu_prop_2
  obtain ⟨h1, h2⟩ :=
    valuation_derivation_product_bounds v R B h_subalgebra_le h_mu_prop_2 (fun b hb => (hB b).mp hb) hunit d hdR term_kwanss
      h_val_pos h_q_in_omega_set
  obtain ⟨δ, h_coefficient_3, h_delta_orthogonality⟩ := derivation_adjustment_existence_derivations_and_power_series_independence v (B : Set K) d _ h1 h2
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hvs
  have hvs' : v s < 1 := by
    rw [map_inv₀] at hvs
    exact (one_lt_inv₀ ((Valuation.pos_iff v).mpr hs0)).mp hvs
  refine ⟨v.valuationSubring, δ,
    fun a ha => (v.mem_valuationSubring_iff a).mpr (h_mu_prop_2 a (hAB a ha)),
    fun a ha => (v.mem_valuationSubring_iff _).mpr (h_coefficient_3 a (hAB a ha)), ?_⟩
  rw [v.mem_valuationSubring_iff]
  exact not_le.mpr (h_delta_orthogonality s hs0 hvs')

end valuation_height_bounds_3.derivations_and_power_series_independence
