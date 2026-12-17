import Proofs.valuation_wronskian_implications

noncomputable section

open Polynomial

namespace bounded_height_framework_2.schneider_transcendence_height.valuation_module_set_properties

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem integral_polynomial_small_valuation {O : ValuationSubring L} {E : IntermediateField k L} {ε : L}
    (hε : O.valuation ε = 1) (h_eps_bound_3 : IsAlgebraic E ε) :
    ∃ Q : E[X], (∀ i, (Q.coeff i : L) ∈ O) ∧ O.valuation (Q.leadingCoeff : L) = 1 ∧
      O.valuation (aeval ε Q) < 1 := by
  classical
  set P := minpoly E ε
  have hP0 : P ≠ 0 := minpoly.ne_zero h_eps_bound_3.isIntegral
  have hPε : aeval ε P = 0 := minpoly.aeval E ε
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hmax⟩ := P.support.exists_max_image (fun i => O.valuation (P.coeff i : L))
    (nonempty_support_iff.mpr hP0)
  set c := P.coeff i0
  have hc : c ≠ 0 := mem_support_iff.mp kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have supported_by_k : (c : L) ≠ 0 := by exact_mod_cast hc
  have hvc : O.valuation (c : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr supported_by_k
  set a : ℕ → E := fun i => c⁻¹ * P.coeff i with ha
  have max_height_le_n_times : ∀ i, O.valuation (a i : L) ≤ 1 := by
    intro i
    by_cases hi : i ∈ P.support
    · have h := hmax i hi
      simp only [ha, IntermediateField.coe_mul, IntermediateField.coe_inv, map_mul, map_inv₀]
      rw [inv_mul_le_iff₀ (zero_lt_iff.mpr hvc), mul_one]
      exact h
    · simp [ha, notMem_support_iff.mp hi]
  have inv_mul_cancel_5 : a i0 = 1 := inv_mul_cancel₀ hc
  set N := P.natDegree
  set S := (Finset.range (N + 1)).filter (fun j => O.valuation (a j : L) = 1)
  have h_i0_mem : i0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, inv_mul_cancel_5]
    exact ⟨Nat.lt_succ_of_le (le_natDegree_of_mem_supp i0 kernel_preservation_bounded_height_polynomials_and_eigenform_exi), by simp⟩
  set d := S.max' ⟨i0, h_i0_mem⟩
  have h_sum_in_span : d ∈ S := S.max'_mem _
  have term_cwfaqo : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp h_sum_in_span).1)
  have h_val_lt_one_9 : O.valuation (a d : L) = 1 := (Finset.mem_filter.mp h_sum_in_span).2
  have hgt : ∀ j, d < j → O.valuation (a j : L) < 1 := by
    intro j hj
    refine lt_of_le_of_ne (max_height_le_n_times j) fun h1 => ?_
    by_cases h_power_eq_2 : j ≤ N
    · have h_mem_filter_12 : j ∈ S := by simp [S, h_power_eq_2, h1]
      exact absurd (S.le_max'     j h_mem_filter_12) (not_le.mpr hj)
    · have h0 : P.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (not_le.mp h_power_eq_2)
      simp [ha, h0] at h1
  set Q : E[X] := ∑ i ∈ Finset.range (d + 1), monomial i (a i)
  have one_minus_eps_commutes_with_ad : ∀ i, Q.coeff i = if i ≤ d then a i else 0 := by
    intro i
    simp [Q, coeff_monomial]
  refine ⟨Q, fun i => ?_, ?_, ?_⟩
  · rw [one_minus_eps_commutes_with_ad]
    split_ifs
    · exact (O.valuation_le_one_iff _).mp (max_height_le_n_times i)
    · simp
  · have matrix_det_norm_lower_bound : a d ≠ 0 := by
      intro h0
      simp [h0] at h_val_lt_one_9
    have total_coeff_degree : Q.natDegree = d := by
      refine natDegree_eq_of_le_of_coeff_ne_zero
        (natDegree_le_iff_coeff_eq_zero.mpr fun M hM => ?_) ?_
      · rw [one_minus_eps_commutes_with_ad]
        simp [not_le.mpr hM]
      · rw [one_minus_eps_commutes_with_ad]
        simpa using matrix_det_norm_lower_bound
    rw [leadingCoeff, total_coeff_degree, one_minus_eps_commutes_with_ad]
    simpa using h_val_lt_one_9
  · have hQe : aeval ε Q = ∑ i ∈ Finset.range (d + 1), (a i : L) * ε ^ i := by
      simp [Q, map_sum, aeval_monomial]
    have hsum : ∑ i ∈ Finset.range (N + 1), (a i : L) * ε ^ i = 0 := by
      have h := congrArg (fun y => (c : L)⁻¹ * y) hPε
      simp only [aeval_eq_sum_range, Finset.mul_sum, mul_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [ha, Algebra.smul_def, mul_assoc]
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ term_cwfaqo), ← hQe] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg]
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [map_mul, map_pow, hε, one_pow, mul_one]
    exact hgt i (Nat.succ_le_iff.mp (Finset.mem_Ico.mp hi).1)

end bounded_height_framework_2.schneider_transcendence_height.valuation_module_set_properties
