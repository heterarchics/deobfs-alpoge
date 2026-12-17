import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

namespace valued_field_single_element

private theorem valued_field_element_eq_of_R_eq {k F : Type} [Field k] [Field F] [Algebra k F] {P Q : valuation_subring_data_reduced_basis_valuation k F}
    (h : P.R = Q.R) : P = Q := by
  cases P; cases Q; cases h; rfl

private theorem witt_vector_single_valuation {k F : Type} [Field k] [Field F] [Algebra k F] (P : valuation_subring_data_reduced_basis_valuation k F)
    (n : ℤ) : divisor_data.degree_2 (Finsupp.single P n : divisor_data k F) = n := by
  simp [divisor_data.degree_2, Finsupp.sum_single_index]

end valued_field_single_element

open valued_field_single_element in
theorem opaque_implication_chain_reduced_basis_valuation_3 : finrank_degree_formula → infinitely_many_valuations → implication_chain_d_reduced_basis_valuation := by
  intro log_ratio_nonneg limit_of_frobenius_twists h_reg_cond _ hPl _ _ _ _ k F k' F' _ _ _ _ _ _ _ _ _ _ _ hC hC' h_intro_38
  have := hC
  have := hC'
  have : Nonempty (valuation_subring_data_reduced_basis_valuation k F) := by
    have := limit_of_frobenius_twists k F
    infer_instance
  obtain P := Classical.arbitrary (valuation_subring_data_reduced_basis_valuation k F)
  obtain ⟨P', hP', hU⟩ := (hPl k F k' F' hC hC' h_intro_38).2 P
  set n : ℤ := ((2 * genus_2 k F + 2 * genus_2 k' F' : ℕ) : ℤ) with hn
  have h1 : ∀ (Q : valuation_subring_data_reduced_basis_valuation k F) (Q' : valuation_subring_data_reduced_basis_valuation k' F'), Q'.R.comap (algebraMap F F') = Q.R →
      (Finsupp.single P' n : divisor_data k' F') Q' = (Finsupp.single P n : divisor_data k F) Q := by
    intro Q Q' hQ
    by_cases hq : P = Q
    · subst hq
      simp [hU Q' hQ]
    · have hq' : P' ≠ Q' := by
        rintro rfl
        exact hq (valued_field_element_eq_of_R_eq (hP'.symm.trans hQ))
      simp [hq, hq']
  have h2 : ∀ Q' : valuation_subring_data_reduced_basis_valuation k' F', (∀ Q : valuation_subring_data_reduced_basis_valuation k F, Q'.R.comap (algebraMap F F') ≠ Q.R) →
      (Finsupp.single P' n : divisor_data k' F') Q' = 0 := by
    intro Q' hQ
    have hq : P' ≠ Q' := by
      rintro rfl
      exact hQ P hP'
    simp [hq]
  have q_exists := h_reg_cond k F k' F' hC hC' h_intro_38 _ _ h1 h2
  have hF := log_ratio_nonneg k F (Finsupp.single P n) (by rw [witt_vector_single_valuation]; omega)
  have hF' := log_ratio_nonneg k' F' (Finsupp.single P' n) (by rw [witt_vector_single_valuation]; omega)
  rw [witt_vector_single_valuation] at hF hF'
  rw [q_exists] at hF'
  omega

end bounded_height_framework.reduced_basis_valuation
