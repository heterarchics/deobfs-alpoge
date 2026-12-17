import Proofs.valuation_subring_cover

namespace bounded_height_framework_2.main_multivariable_approximation

open bounded_height_framework_2.V.extended_scheme_height_properties MvPolynomial

theorem bounded_presentation_nonempty : nonempty_kahler_differential_scheme_theory_2 := by
  intro k _ V
  classical
  obtain ⟨b, hb⟩ := V.relevant
  have kernel_nonzero : V.coeff_in_W_of_sum_mem b ≠ 0 := by
    intro h
    exact hb (Ideal.Quotient.eq_zero_iff_mem.1 ((FaithfulSMul.algebraMap_eq_zero_iff _ _).1 h))
  let y : Fin (V.M + 1) → V.function_field_adjoin := fun i =>
    ⟨V.coeff_in_W_of_sum_mem i / V.coeff_in_W_of_sum_mem b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩
  let x : Fin (V.M + 1 + 1) → V.function_field_adjoin := Fin.cons 1 fun i => if y i = 0 then 1 else y i
  have hy : ∀ i, y i ∈ IntermediateField.adjoin k (Set.range x) := by
    intro i
    by_cases h : y i = 0
    · rw [h]; exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [x, h]⟩
  refine ⟨⟨V.M + 1, x, rfl, ?_, ?_⟩⟩
  · intro i
    refine Fin.cases (by simp [x]) (fun i => ?_) i
    by_cases h : y i = 0 <;> simp [x, h]
  · rw [eq_top_iff]
    rintro ⟨z, hz⟩ -
    induction hz using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨i, j, _, rfl⟩ := hz
      have h := div_mem (hy i) (hy j)
      convert h using 1
      apply Subtype.ext
      simp only [y, IntermediateField.coe_div]
      rw [div_div_div_cancel_right₀ kernel_nonzero]
    | algebraMap a => exact IntermediateField.algebraMap_mem _ a
    | add a c _ _ ha hc => exact add_mem ha hc
    | inv a _ ha => exact inv_mem ha
    | mul a c _ _ ha hc => exact mul_mem ha hc

end bounded_height_framework_2.main_multivariable_approximation
