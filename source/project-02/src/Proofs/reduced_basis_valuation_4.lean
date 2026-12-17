import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

theorem nonempty_frame (hFE : exists_derivation_unit_value) {k F : Type} [Field k] [Field F] [Algebra k F] [hK : alg_closed_char_zero_with_transcendental_ext k F] :
    Nonempty (Frame k F) := by
  obtain ⟨x, hx, -⟩ := hK.finite_type_integral_finitely_generated
  have hnc : ∀ c : k, x ≠ algebraMap k F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hFE k F x hnc
  exact ⟨⟨x, D, hD⟩⟩

theorem divisor_data.witt_vector_single_valuation {k F : Type} [Field k] [Field F] [Algebra k F] (P : valuation_subring_data_reduced_basis_valuation k F) (n : ℤ) :
    divisor_data.degree_2 (Finsupp.single P n : divisor_data k F) = n := by
  unfold divisor_data.degree_2
  exact Finsupp.sum_single_index rfl

theorem conj_prop_l_holds : conj_prop_l_conjunction_under_hypotheses := by
  intro h_matrix_eq prod_ne_zero_3 hDN h_val_bound_23 h_finrank_le_s hI h_d_mul_d_inv morphism_evaluation_at_points hM hFE hIP
  have h_intro_vars : finrank_degree_formula := by
    intro k F _ _ _ _ E hE
    obtain ⟨Φ⟩ := nonempty_frame hFE (k := k) (F := F)
    have h := h_matrix_eq k F Φ E
    have cone_height_bound : (Φ.K - E).degree_2 < 0 := by
      rw [divisor_data.degree_sub, prod_ne_zero_3 k F Φ]; omega
    rw [hDN k F _ cone_height_bound, finrank_bot] at h
    push_cast at h
    omega
  refine ⟨h_intro_vars, ?_, ?_⟩
  · intro k F _ _ _ _ E P hE
    have h1 := h_intro_vars k F E (by omega)
    have h2 := h_intro_vars k F (E - Finsupp.single P 1) (by rw [divisor_data.degree_sub, divisor_data.witt_vector_single_valuation]; omega)
    rw [divisor_data.degree_sub, divisor_data.witt_vector_single_valuation] at h2
    omega
  · intro k F _ _ _ _ E hE
    have := hIP k F
    obtain ⟨P⟩ : Nonempty (valuation_subring_data_reduced_basis_valuation k F) := inferInstance
    set A : divisor_data k F := E - (E.degree_2 + 1) • Finsupp.single P 1 with hA
    have auxiliary_result : A.degree_2 = -1 := by
      rw [hA, divisor_data.degree_sub, divisor_data.divisor_smul_coeff, divisor_data.witt_vector_single_valuation]; ring
    have h_le_sup_left : A ≤ E := by
      intro Q
      rw [hA, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      have : 0 ≤ (Finsupp.single P (1 : ℤ)) Q := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      nlinarith
    have h := h_finrank_le_s k F A E h_le_sup_left
    rw [hDN k F A (by omega), finrank_bot, divisor_data.degree_sub, auxiliary_result] at h
    push_cast at h
    omega

end bounded_height_framework.reduced_basis_valuation
