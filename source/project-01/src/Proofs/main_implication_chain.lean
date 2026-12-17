module
public import Proofs.witt_vector_jacobian_substitution

@[expose] public section

namespace bounded_height_framework_2.V.four_distinct_indices
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.height_bound_implications.bounded_pole_structure bounded_height_framework_2.height_bound_implications.subalgebra_extension_existence
open Fintype (card)

theorem main_theorem_implication_chain_holds_number_field_approximation_and_witt_vectors : main_theorem_implication_chain_number_field_approximation_and_witt_vectors := by
  intro hU h_const_apply kernel_nonzero h_homogeneous_in_set h_bound_106 hch h_factorization_13 hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y hν hg hρ hp hy
  set e := Fintype.equivFin (σ ⊕ ν)
  have hf : ∀ i, (witt_vector_variable_substitution e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold witt_vector_variable_substitution
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  obtain ⟨η, h_eta_eq, h_sum_existence⟩ := hinv p K (card (σ ⊕ ν)) (2 ^ l) (2 ^ δ) (witt_vector_variable_substitution e ρ) hf
  obtain ⟨q, zero_character_bounded_denominator, hc, ht, hw, h_analytic_factor, hk⟩ :=
    hU p K σ ν ρ g δ l y e (hch p K).1 h_factorization_13 η h_eta_eq hν hg hρ hp hy
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (weight_exponent p i) b ≤ (l + 10 * g + 10) * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨frobenius_lift_polynomial p K e (2 ^ l) (l + 10 * g + 10) q, kernel_nonzero p K _ _ e _ _ q ht' zero_character_bounded_denominator,
    h_const_apply p K _ _ e _ _ q hc ht', h_homogeneous_in_set p K σ ν ρ l y _ _ e η h_sum_existence q ht' hw hk, ?_⟩
  exact h_bound_106 p K ⟨(hch p K).2.1, (hch p K).2.2.1, (hch p K).2.2.2⟩ _ e l g _ _ _ q hg (by omega)
    (le_trans hg (by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
    hc ht' hw h_analytic_factor

end bounded_height_framework_2.V.four_distinct_indices
