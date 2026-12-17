import Proofs.principal_divisor_class
import Proofs.frame_derivative_root
import Proofs.reduced_basis_valuation_4

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

theorem instance_reduced_basis_valuation_3 : conj_prop_n_implication_chain := by
  intro h_matrix_eq prod_ne_zero_3 log_ratio_nonneg h_product_bound_6 hI h_d_mul_d_inv morphism_evaluation_at_points hM hFE hA hC hR k F _ _ _ _ P Q hg hPQ
  set E : divisor_data k F := Finsupp.single Q 1 - Finsupp.single P 1 with hE
  have finrank_bound_2 : E.degree_2 = 0 := by rw [hE, divisor_data.degree_sub, divisor_data.witt_vector_single_valuation, divisor_data.witt_vector_single_valuation]; ring
  have hl := log_ratio_nonneg k F E (by rw [finrank_bound_2, hg]; norm_num)
  rw [finrank_bound_2, hg] at hl
  have kernel_nonzero : bounded_element_submodule k E ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hl; norm_num at hl
  obtain ⟨x, hxE, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kernel_nonzero
  rw [hI k F] at hxE
  have independent_on_Z : ∀ R : valuation_subring_data_reduced_basis_valuation k F, -(E R) ≤ R.to_fin_conversion x := fun R => (hxE R).resolve_left hx0
  have hD0 : ∀ R : valuation_subring_data_reduced_basis_valuation k F, (property_closed_under_division k x + E) R = 0 := by
    have hnn : ∀ R, 0 ≤ (property_closed_under_division k x + E) R := by
      intro R; rw [Finsupp.add_apply, valuation_agrees_with morphism_evaluation_at_points hx0]; have := independent_on_Z R; omega
    have hsum : (property_closed_under_division k x + E).degree_2 = 0 := by rw [divisor_data.add_is_additive, h_d_mul_d_inv k F x hx0, finrank_bound_2]; ring
    intro R
    by_contra r_nonneg
    have hmem : R ∈ (property_closed_under_division k x + E).support := Finsupp.mem_support_iff.mpr r_nonneg
    unfold divisor_data.degree_2 Finsupp.sum at hsum
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun R _ => hnn R)).mp hsum R hmem
    exact r_nonneg this
  have submodule_base_change : ∀ R : valuation_subring_data_reduced_basis_valuation k F, R.to_fin_conversion x = -(E R) := by
    intro R; have := hD0 R; rw [Finsupp.add_apply, valuation_agrees_with morphism_evaluation_at_points hx0] at this; omega
  have h_conjugation : E P = -1 := by
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg hPQ.symm, if_pos rfl]; norm_num
  have h_adjoin_le_q : E Q = 1 := by
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_pos rfl, if_neg hPQ]; norm_num
  have h_taylor_eq : ∀ R, R ≠ P → R ≠ Q → E R = 0 := by
    intro R h1 h2
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg (Ne.symm h2),
      if_neg (Ne.symm h1)]; norm_num
  have hxP : P.to_fin_conversion x = 1 := by rw [submodule_base_change, h_conjugation]; norm_num
  have hxQ : Q.to_fin_conversion x = -1 := by rw [submodule_base_change, h_adjoin_le_q]
  refine ⟨x, hxP, hxQ, fun R h1 h2 => by rw [submodule_base_change, h_taylor_eq R h1 h2]; norm_num, ?_⟩
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    intro c hc
    have hc0 : c ≠ 0 := by rintro rfl; exact hx0 (by simpa using hc)
    rw [hc, hC k F P c hc0] at hxP
    norm_num at hxP
  obtain ⟨_, degree_bound_eq_2⟩ := h_product_bound_6 k F x hnc
  have h_log_level_div : property_closed_under_division k x = Finsupp.single P 1 - Finsupp.single Q 1 := by
    ext R
    rw [valuation_agrees_with morphism_evaluation_at_points hx0, submodule_base_change, hE]
    simp only [Finsupp.sub_apply]
    ring
  have hpd : (property_closed_under_division k x).derivation_negativity_degree = 1 := by
    rw [h_log_level_div]
    unfold divisor_data.derivation_negativity_degree
    rw [Finsupp.sum_of_support_subset _ (s := {P, Q}) ?_ _ (fun _ _ => by simp)]
    · rw [Finset.sum_pair hPQ]
      simp [Finsupp.single_apply, hPQ, hPQ.symm]
    · intro R hR
      rw [Finsupp.mem_support_iff] at hR
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra h
      push_neg at h
      apply hR
      simp [Finsupp.single_apply, Ne.symm h.1, Ne.symm h.2]
  rw [hpd] at degree_bound_eq_2
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp (by exact_mod_cast degree_bound_eq_2.symm)

end bounded_height_framework.reduced_basis_valuation
