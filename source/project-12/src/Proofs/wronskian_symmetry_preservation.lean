import Proofs.wronskian_scalar_properties

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem wronskian_permutation_scaling (a : Fin 4 → F) (ζ : F) (hc : D ζ = 0) (i j : Fin 4) :
    pairwise_wronskian D ![a 0, ζ * a 3, a 2, ζ * a 1] i j = ![1, ζ, 1, ζ] i * ![1, ζ, 1, ζ] j * pairwise_wronskian D a (![0, 3, 2, 1] i) (![0, 3, 2, 1] j) := by
  fin_cases i <;> fin_cases j <;> simp [pairwise_wronskian, Derivation.leibniz, hc] <;> ring

theorem wronskian_swap_preservation {a : Fin 4 → F} (s : valuation_family_main_theorem.sub_equiv_inductive D a) : valuation_family_main_theorem.sub_equiv_inductive D ![a 0, a 2, a 1, a 3] := by
  obtain ⟨e, n, ⟨one_le_I1, three_le_two_pow_I1, one_le_Co_choice_cardinality_bounds_2⟩, m⟩ := s
  refine ⟨?_, fun k => ?_, ⟨three_le_two_pow_I1, one_le_I1, ?_⟩, fun k l exists_compatible_beta => ?_⟩
  · simp; linear_combination e
  · fin_cases k <;> simp [n]
  · simpa using one_le_Co_choice_cardinality_bounds_2
  · have : pairwise_wronskian D ![a 0, a 2, a 1, a 3] k l = pairwise_wronskian D a (![0, 2, 1, 3] k) (![0, 2, 1, 3] l) := by
      fin_cases k <;> fin_cases l <;> simp [pairwise_wronskian]
    rw [this]; apply m
    fin_cases k <;> fin_cases l <;> simp_all

theorem wronskian_zeta_scaling_preservation {a : Fin 4 → F} {ζ : F} (hz : ζ ^ 8 = -1) (hc : D ζ = 0) (s : valuation_family_main_theorem.sub_equiv_inductive D a) :
    valuation_family_main_theorem.sub_equiv_inductive D ![a 0, ζ * a 3, a 2, ζ * a 1] := by
  obtain ⟨e, n, ⟨one_le_I1, three_le_two_pow_I1, one_le_Co_choice_cardinality_bounds_2⟩, m⟩ := s
  have norm_nonneg_z : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have opaque_ten_hypothesis_implication_chain : ∀ x : F, (ζ * x) ^ 8 = -x ^ 8 := fun x => by rw [mul_pow, hz]; ring
  refine ⟨?_, fun k => ?_, ⟨?_, by simpa using three_le_two_pow_I1, ?_⟩, fun k l exists_compatible_beta => ?_⟩
  · simp [opaque_ten_hypothesis_implication_chain]; linear_combination e
  · fin_cases k <;> simp [n, norm_nonneg_z]
  · simp [opaque_ten_hypothesis_implication_chain]; intro h; exact one_le_Co_choice_cardinality_bounds_2 (by linear_combination h)
  · simp [opaque_ten_hypothesis_implication_chain]; intro h; exact one_le_I1 (by linear_combination h)
  · rw [wronskian_permutation_scaling a ζ hc]
    have boolean_component_weight : ∀ k : Fin 4, ![1, ζ, 1, ζ] k ≠ 0 := fun k => by fin_cases k <;> simp [norm_nonneg_z]
    refine mul_ne_zero (mul_ne_zero (boolean_component_weight k) (boolean_component_weight l)) (m _ _ ?_)
    fin_cases k <;> fin_cases l <;> simp_all

theorem wronskian_cyclic_preservation {a : Fin 4 → F} {ζ : F} (hz : ζ ^ 8 = -1) (hc : D ζ = 0) (s : valuation_family_main_theorem.sub_equiv_inductive D a) (i : Fin 3) :
    valuation_family_main_theorem.sub_equiv_inductive D (valuation_family_main_theorem.flat_case_split ζ i a) := by
  fin_cases i
  · exact s
  · exact wronskian_swap_preservation s
  · exact wronskian_zeta_scaling_preservation hz hc s

theorem height_bound_under_conditions_valuation_derivation_core [CharZero K] {a : Fin 4 → F} (hf : derivation_kernel_condition D) (w : valuation_family_main_theorem.wronskian_linear_combination) (s : valuation_family_main_theorem.sub_equiv_inductive D a) :
    valuation_family_main_theorem.max_valuation_uniform K a := by
  obtain ⟨e, n, ⟨one_le_I1, three_le_two_pow_I1, one_le_Co_choice_cardinality_bounds_2⟩, m⟩ := s
  have h := w K F D ![1, -1, -1, 1] a hf (fun i => ⟨by fin_cases i <;> simp, n i⟩)
    (by simp [Fin.sum_univ_four]; linear_combination e)
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      all_goals first
        | exact fun h => one_le_I1 (by linear_combination h)
        | exact fun h => three_le_two_pow_I1 (by linear_combination h)
        | exact fun h => one_le_Co_choice_cardinality_bounds_2 (by linear_combination h)
        | exact fun h => one_le_I1 (by linear_combination -h)
        | exact fun h => three_le_two_pow_I1 (by linear_combination -h)
        | exact fun h => one_le_Co_choice_cardinality_bounds_2 (by linear_combination -h)
        | exact fun h => one_le_I1 (by linear_combination e + h)
        | exact fun h => three_le_two_pow_I1 (by linear_combination e + h)
        | exact fun h => one_le_Co_choice_cardinality_bounds_2 (by linear_combination e + h)
        | exact fun h => one_le_I1 (by linear_combination h - e)
        | exact fun h => three_le_two_pow_I1 (by linear_combination h - e)
        | exact fun h => one_le_Co_choice_cardinality_bounds_2 (by linear_combination h - e)
        | exact fun h => one_le_I1 (by linear_combination -h - e)
        | exact fun h => three_le_two_pow_I1 (by linear_combination -h - e)
        | exact fun h => one_le_Co_choice_cardinality_bounds_2 (by linear_combination -h - e)
        | exact fun h => one_le_I1 (by linear_combination e - h)
        | exact fun h => three_le_two_pow_I1 (by linear_combination e - h)
        | exact fun h => one_le_Co_choice_cardinality_bounds_2 (by linear_combination e - h))
    ⟨0, 1, m 0 1 (by decide)⟩
  exact h.2.1

end
end bounded_height_framework.valuation_derivation_core
