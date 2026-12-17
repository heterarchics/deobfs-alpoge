import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem localization_main_result : local_triple_implication_a := by
  intro T hV left_kernel_of_one_minus_eps L _ S γ n hB hn
  have hC := T.extended_scheme_structure_instance.def_X
  obtain ⟨hd, -, hgen, h_integrable_9, full_closure_witness, cone_witt_cond, -⟩ := T.extended_scheme_structure_instance.model.skel L S
  have sec := fun (y : ∀ i, S.K i) => cone_witt_cond n 0 y (fun _ _ => rfl)
  have h_nonzero_9 : ∀ β ∈ S.two_element_finset, ∃ y ∈ S.poly_degree_bound_structure n 0, β.2.val (y β.1 * S.gen β ^ n) ≠ 0 := by
    intro β hβ
    have beta_prime_bound : β ∈ S.count_in_N := (Finset.mem_filter.mp hβ).1
    obtain ⟨h2, -⟩ := (full_closure_witness hB β beta_prime_bound).2 hβ
    obtain ⟨-, kernel_nonzero, -⟩ := h_integrable_9 β beta_prime_bound h2
    obtain ⟨y, hy, frame_derivative_formula⟩ := hV L S {β} n (fun _ => 1) hB (by simpa using hβ)
      (by simpa using kernel_nonzero) (by omega)
    exact ⟨y, hy, by rw [frame_derivative_formula β (Finset.mem_singleton_self β)]; exact one_ne_zero⟩
  have nonzero_exists : ∀ β ∈ S.count_in_N, ∃ y ∈ S.poly_degree_bound_structure n 0, β.2.val (y β.1 * S.gen β ^ n) ≠ 0 := by
    intro β hβ
    by_cases hpos : 0 < S.d β.1
    · exact h_nonzero_9 β (Finset.mem_filter.mpr ⟨hβ, hpos⟩)
    · have h0 : S.d β.1 = 0 := le_antisymm (not_lt.mp hpos) (hB.1 β.1).1
      have base_result_concludes_main_package : S.H_dominates_image β ∈ S.two_element_finset :=
        Finset.mem_filter.mpr ⟨S.action_membership_equiv.mpr hβ, (hB.2 β hβ).mp h0⟩
      obtain ⟨y, hy, frame_derivative_formula⟩ := h_nonzero_9 _ base_result_concludes_main_package
      refine ⟨y, hy, ?_⟩
      rw [((sec y).mp hy).2 β hβ]
      exact mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) frame_derivative_formula
  obtain ⟨j, Q⟩ := γ
  by_cases hγ : (⟨j, Q⟩ : S.dependent_pair_type) ∈ S.count_in_N
  · exact nonzero_exists _ hγ
  by_cases hpos : 0 < S.d j
  · exact (left_kernel_of_one_minus_eps L S ⟨j, Q⟩ n hpos).1 hn hγ
  have h0 : S.d j = 0 := le_antisymm (not_lt.mp hpos) (hB.1 j).1
  have hg : genus_2 L (S.K j) = 0 := (hB.1 j).2 h0
  have complex_sign_to_zmod2 : 0 < S.val j := by
    have := hd j
    rw [h0, hg] at this
    omega
  obtain ⟨⟨i, P⟩, hP⟩ := Finset.card_pos.mp complex_sign_to_zmod2
  obtain ⟨h_find_spec, rfl⟩ := Finset.mem_filter.mp hP
  obtain ⟨y, hy, frame_derivative_formula⟩ := nonzero_exists _ h_find_spec
  refine ⟨y, hy, ?_⟩
  have hy0 : y i ≠ 0 := by
    intro h
    apply frame_derivative_formula
    change P.val (y i * S.gen ⟨i, P⟩ ^ n) = 0
    rw [h, zero_mul]
    exact (P.val_eq_zero_iff_nonunit hC (P.zero_base_valuation_arithmetic_laurent_series 0)).mpr (P.zero_base_valuation_arithmetic_laurent_series 1)
  have hR := (hC.valuation_ring_membership L (S.K i) _ (y i)).mp (((sec y).mp hy).1 i)
  set D : divisor_data L (S.K i) := property_closed_under_division L (y i) + (n • (S.X i).K + n • S.indicator_divisor i) with hD
  have h_divisor_2 : ∀ R : valuation_subring_data_reduced_basis_valuation L (S.K i), D R = R.to_fin_conversion (y i) + (n * (S.X i).K R + n * S.indicator_divisor i R) := by
    intro R
    simp [hD, valuation_agrees_with hC.valuation_finite_support_3 hy0]
  have h_log_disc_nonneg_2 : ∀ R : valuation_subring_data_reduced_basis_valuation L (S.K i), 0 ≤ D R := by
    intro R
    have := (R.iff_le_valuation hy0).mp (hR R)
    simp at this
    rw [h_divisor_2]
    linarith
  have total_deg_le_d : D.degree_2 = 0 := by
    rw [hD, divisor_data.add_is_additive, divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, divisor_data.divisor_smul_coeff,
      hC.valuation_sep L (S.K i) (y i) hy0]
    have : S.d i = ((S.X i).K + S.indicator_divisor i).degree_2 := rfl
    rw [divisor_data.add_is_additive] at this
    rw [← mul_add, ← this, h0]
    ring
  have h_diff_on_aeval : D Q = 0 := by
    by_cases hQ : Q ∈ D.support
    · unfold divisor_data.degree_2 Finsupp.sum at total_deg_le_d
      exact (Finset.sum_eq_zero_iff_of_nonneg fun R _ => h_log_disc_nonneg_2 R).mp total_deg_le_d Q hQ
    · exact Finsupp.notMem_support_iff.mp hQ
  obtain ⟨hg0, h_gen_bound⟩ := hgen ⟨i, Q⟩
  have h_c_times_e_ne_zero : y i * S.gen ⟨i, Q⟩ ^ n ≠ 0 := mul_ne_zero hy0 (zpow_ne_zero _ hg0)
  have add_order_eq_n : Q.to_fin_conversion (y i * S.gen ⟨i, Q⟩ ^ n) = 0 := by
    rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio L (S.K i) Q _ _ hy0 (zpow_ne_zero _ hg0), Q.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio hg0]
    change Q.to_fin_conversion (y i) + n * Q.to_fin_conversion (S.gen ⟨i, Q⟩) = 0
    rw [h_gen_bound]
    rw [h_divisor_2] at h_diff_on_aeval
    change Q.to_fin_conversion (y i) + n * ((S.X i).K Q + S.indicator_divisor i Q) = 0
    linarith
  exact (Q.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC h_c_times_e_ne_zero ((Q.iff_le_valuation h_c_times_e_ne_zero).mpr add_order_eq_n.ge)).mpr add_order_eq_n

end bounded_height_framework.scheme_height_bounds.Loc
