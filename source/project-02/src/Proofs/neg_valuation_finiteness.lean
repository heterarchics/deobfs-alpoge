import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

namespace negative_valuation_finiteness

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem adjoin_inv_eq_adjoin_negative_valuation_finiteness {x : F} :
    IntermediateField.adjoin k {x⁻¹} = IntermediateField.adjoin k {x} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self k x)
  · rw [IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k x⁻¹)

private theorem negative_valuation_support_finite (morphism_evaluation_at_points : valuation_finite_support) [alg_closed_char_zero_with_transcendental_ext k F] {x : F} (hx : x ≠ 0) :
    (Function.support fun P : valuation_subring_data_reduced_basis_valuation k F => max 0 (-P.to_fin_conversion x)).Finite :=
  (morphism_evaluation_at_points k F x hx).subset fun P hP => by
    simp only [Function.mem_support] at hP
    simp only [Set.mem_ofPred_eq]
    omega

private theorem sum_neg_valuation_finite (morphism_evaluation_at_points : valuation_finite_support) [alg_closed_char_zero_with_transcendental_ext k F] {x : F} (hx : x ≠ 0) :
    (property_closed_under_division k x).derivation_negativity_degree = ∑ P ∈ (morphism_evaluation_at_points k F x hx).toFinset, max 0 (-P.to_fin_conversion x) := by
  unfold divisor_data.derivation_negativity_degree
  rw [Finsupp.sum_of_support_subset _ (s := (morphism_evaluation_at_points k F x hx).toFinset)]
  · exact Finset.sum_congr rfl fun P _ => by rw [valuation_agrees_with morphism_evaluation_at_points hx]
  · intro P hP
    rw [Finsupp.mem_support_iff, valuation_agrees_with morphism_evaluation_at_points hx] at hP
    simpa using hP
  · intro _ _
    simp

private theorem another_sum_neg_valuation_finite (morphism_evaluation_at_points : valuation_finite_support) [alg_closed_char_zero_with_transcendental_ext k F] {x : F} (hx : x ≠ 0) :
    (neg_val_definition k x).degree_2 = ∑ P ∈ (morphism_evaluation_at_points k F x hx).toFinset, max 0 (-P.to_fin_conversion x) := by
  have hsupp := negative_valuation_support_finite (k := k) morphism_evaluation_at_points hx
  unfold divisor_data.degree_2
  rw [Finsupp.sum_of_support_subset _ (s := (morphism_evaluation_at_points k F x hx).toFinset)]
  · unfold neg_val_definition
    exact Finset.sum_congr rfl fun P _ => by rw [divisor_data.finite_support_sum_eval _ hsupp]
  · intro P hP
    unfold neg_val_definition at hP
    rw [Finsupp.mem_support_iff, divisor_data.finite_support_sum_eval _ hsupp] at hP
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    omega
  · intro _ _
    rfl

private theorem neg_valuation_sum_nonnegative (morphism_evaluation_at_points : valuation_finite_support) [alg_closed_char_zero_with_transcendental_ext k F] {x : F} (hx : x ≠ 0) :
    0 ≤ neg_val_definition k x := by
  have hsupp := negative_valuation_support_finite (k := k) morphism_evaluation_at_points hx
  intro P
  unfold neg_val_definition
  rw [divisor_data.finite_support_sum_eval _ hsupp]
  simp

end negative_valuation_finiteness

open negative_valuation_finiteness in
theorem main_theorem_result_2 : eight_hypotheses_imply_valuation_degree_formula := by
  intro hPL h_support_subset_7 _ h_finrank_le_s h_n_ne_zero_2 morphism_evaluation_at_points hM k F _ _ _ _ x hx
  obtain ⟨-, hfin⟩ := h_n_ne_zero_2 k F x hx
  refine ⟨hfin, ?_⟩
  have hx0 : x ≠ 0 := by simpa using hx 0
  set n : ℤ := (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)
  set d : ℤ := ∑ P ∈ (morphism_evaluation_at_points k F x hx0).toFinset, max 0 (-P.to_fin_conversion x) with hd
  rw [sum_neg_valuation_finite morphism_evaluation_at_points hx0, ← hd]
  apply le_antisymm
  · have hinv : ∀ c : k, x⁻¹ ≠ algebraMap k F c := by
      intro c hc
      apply hx c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
    have h := h_support_subset_7 k F x⁻¹ (morphism_evaluation_at_points k F x hx0).toFinset hinv
    rw [adjoin_inv_eq_adjoin_negative_valuation_finiteness] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun P _ => ?_)) h
    rw [P.valuation_inv_negates hM hx0]
  · obtain ⟨c, hc⟩ := hPL k F x hx
    set l : ℤ := (Module.finrank k (bounded_element_submodule k (0 : divisor_data k F)) : ℤ)
    have hbound : ∀ r : ℕ, (r : ℤ) * n - c ≤ l + r * d := by
      intro r
      have hle : (0 : divisor_data k F) ≤ (r : ℤ) • neg_val_definition k x :=
        smul_nonneg (by positivity) (neg_valuation_sum_nonnegative morphism_evaluation_at_points hx0)
      have h := h_finrank_le_s k F 0 _ hle
      rw [sub_zero, divisor_data.divisor_smul_coeff, another_sum_neg_valuation_finite morphism_evaluation_at_points hx0, ← hd] at h
      exact le_trans (hc r) h
    by_contra hlt
    rw [not_le] at hlt
    have h := hbound (c + l).toNat.succ
    push_cast at h
    nlinarith [Int.self_le_toNat (c + l)]

end bounded_height_framework.reduced_basis_valuation
