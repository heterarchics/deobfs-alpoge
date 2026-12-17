module
public import Proofs.diophantine_approx_main

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_implication_chain_2
open MvPolynomial NumberField
open bounded_height_framework.height_bound_monomial_system (log_house)

namespace monomial_sum_coefficients

theorem map_zero_is_zero_monomial_sum_coefficients {F : Type} [Field F] [NumberField F] : log_house (0 : 𝓞 F) = 0 := by
  simp [log_house, NumberField.house]

theorem monomial_sum_coeff_at_injective_index {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (h_nat_degree_bound : Function.Injective mon) (c : μ → R) (b : μ) :
    (∑ i, monomial (mon i) (c i)).coeff (mon b) = c b := by
  classical
  rw [coeff_sum, Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    simp [coeff_monomial, h_nat_degree_bound.ne hi]
  · simp

theorem monomial_sum_coeff_at_non_index {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ) (c : μ → R)
    (a : σ →₀ ℕ) (ha : ∀ b, mon b ≠ a) : (∑ i, monomial (mon i) (c i)).coeff a = 0 := by
  classical
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_monomial, ha i]

end monomial_sum_coefficients

open monomial_sum_coefficients in
theorem bounded_linear_independence_of_monomials_diophantine_approximation_main_4_2 : monomial_sum_coefficients := by
  intro σ μ _ κ mon h_nat_degree_bound total_coeff_degree F _ _ y L c hL hc hc0 hrel
  refine ⟨∑ b, monomial (mon b) (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hc0
    intro h
    exact hb (by rw [← monomial_sum_coeff_at_injective_index mon h_nat_degree_bound c b, h]; simp)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial (c b) (total_coeff_degree b)
  · intro a
    by_cases ha : ∃ b, mon b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [monomial_sum_coeff_at_injective_index mon h_nat_degree_bound c b]
      exact hc b
    · push Not at ha
      rw [monomial_sum_coeff_at_non_index mon c a ha, map_zero_is_zero_monomial_sum_coefficients]
      exact hL
  · simpa [map_sum, eval_monomial] using hrel

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_implication_chain_2
