import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

private theorem dvr_maximal_valuation_subring {K : Type} [Field K] {R S : ValuationSubring K}
    (hR : IsDiscreteValuationRing R) (hS : S ≠ ⊤) (h : R ≤ S) : R = S := by
  have hbot : ∀ (I : Ideal R) [I.IsPrime], I = ⊥ → R.ofPrime I = ⊤ := by
    rintro I _ rfl
    exact ValuationSubring.ofPrime_bot R
  have hmax : ∀ (I : Ideal R) [I.IsPrime], I = IsLocalRing.maximalIdeal R → R.ofPrime I = R := by
    rintro I _ rfl
    exact ValuationSubring.ofPrime_top R
  have kernel_nonzero : R.idealOfLE S h ≠ ⊥ := by
    intro h0
    apply hS
    rw [← ValuationSubring.ofPrime_idealOfLE R S h]
    exact hbot _ h0
  have hm : (R.idealOfLE S h).IsMaximal := IsPrime.to_maximal_ideal kernel_nonzero
  rw [← ValuationSubring.ofPrime_idealOfLE R S h]
  exact (hmax _ (IsLocalRing.eq_maximalIdeal hm)).symm

theorem discrete_valuation_rings_to_independent_valuations : three_hypotheses_to_independent_valuations := by
  intro hD hM hR k F _ _ _ _ P Q hPQ
  have hle : ¬ Q.R ≤ P.R := fun h =>
    hPQ (valuation_subring_data_reduced_basis_valuation.divisor_eq_of_same_radical (dvr_maximal_valuation_subring (hD k F Q) P.ne_top h).symm)
  obtain ⟨b, h_b_ne_zero_2, h_poly_eval⟩ := SetLike.not_le_iff_exists.mp hle
  have corollary_Q : b ≠ 0 := fun h => h_poly_eval (h ▸ P.R.zero_mem)
  have hPb : P.to_fin_conversion b < 0 := by
    have h1 : ¬ P.upper_tail_sup 0 b := fun h => h_poly_eval ((hR k F P b).mpr h)
    unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup at h1
    push Not at h1
    exact h1.2
  have hQb : 0 ≤ Q.to_fin_conversion b := ((hR k F Q b).mp h_b_ne_zero_2).resolve_left corollary_Q
  refine ⟨b⁻¹, inv_ne_zero corollary_Q, ?_, ?_⟩
  · rw [P.valuation_inv_negates hM corollary_Q]
    omega
  · rw [Q.valuation_inv_negates hM corollary_Q]
    omega

end bounded_height_framework.reduced_basis_valuation
