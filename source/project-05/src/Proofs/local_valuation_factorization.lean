module
public import Proofs.valuation_subring_membership

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.resultant_valuation_derivations
open diophantine_approximation_height_bounds MvPolynomial

theorem element_in_subring_from_local_valuation_condition (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O)
    (hx : ∀ i, P.x i / P.x b ∈ O) (q : PrimeSpectrum (P.base_change_index b))
    (hq : ∀ s : P.base_change_index b, s ∉ q.asIdeal → O.valuation (s : P.K) = 1) {y : P.K}
    (hy : P.algebraic_dependence_pair b q y) : y ∈ O := by
  obtain ⟨s, hs, hsy⟩ := hy
  have hs1 := hq s hs
  have hs0 : (s : P.K) ≠ 0 := by
    rintro h
    rw [h, map_zero] at hs1
    exact zero_ne_one hs1
  have hinv : (s : P.K)⁻¹ ∈ O := O.mem_of_valuation_le_one _ (by rw [map_inv₀, hs1, inv_one])
  rw [← inv_mul_cancel_left₀ hs0 y]
  exact O.mul_mem _ _ hinv (element_in_valuation_subring_resultant_valuation_derivations P O b hQ hx hsy)

theorem unit_valuation_eq_one_and_factorization (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) (q : PrimeSpectrum (P.base_change_index b))
    (hq : ∀ s : P.base_change_index b, s ∉ q.asIdeal → O.valuation (s : P.K) = 1) {j : Fin P.r}
    (hj : P.g j = 1) {u : P.K}
    (hu : P.unit_condition b q u) :
    O.valuation u = 1 ∧ ∃ s ∈ P.base_change_index b, O.valuation s = 1 ∧ s * u ∈ P.base_change_index b := by
  obtain ⟨hu0, hreg⟩ := hu
  obtain ⟨N, h1, h2⟩ := hreg j
  simp only [hj, map_one, one_pow, one_mul] at h1 h2
  have hle := (O.valuation_le_one_iff u).2 (element_in_subring_from_local_valuation_condition P O b hQ hx q hq h1)
  have hle' := (O.valuation_le_one_iff u⁻¹).2 (element_in_subring_from_local_valuation_condition P O b hQ hx q hq h2)
  have hmul : O.valuation u * O.valuation u⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hu0, map_one]
  refine ⟨le_antisymm hle ?_, ?_⟩
  · calc (1 : _) = O.valuation u * O.valuation u⁻¹ := hmul.symm
      _ ≤ O.valuation u * 1 := by gcongr
      _ = O.valuation u := mul_one _
  · obtain ⟨s, hs, transcendence_basis_implies_intermediate_field_generation⟩ := h1
    exact ⟨s, s.2, hq s hs, transcendence_basis_implies_intermediate_field_generation⟩

end bounded_height_framework.height_bound_counting_lift.resultant_valuation_derivations
