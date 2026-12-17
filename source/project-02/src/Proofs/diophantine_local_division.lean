import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem diophantine_implies_local_division_localization_main_results : local_implication_double_b := by
  intro T hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β hn h hh μ hμ
  have hC := T.extended_scheme_structure_instance.def_X
  have smul_2 := (hI L Ω F t₀ hB X b S M hM β).2.2.2.2.2.1
  by_cases mu_is_nonzero : μ = 0
  · refine ⟨0, (M.ring hC β).zero_mem, 0, (M.ring hC β).zero_mem, ?_⟩
    simpa [mu_is_nonzero] using hμ
  obtain ⟨n, e, c, c', u, -, c1, hu, rfl⟩ := T.laurent L Ω F t₀ hB X b S M hM β h hh
  obtain ⟨d, d0, -, d2⟩ := (hM.par β).2.2 hn
  have x1 : M.par β ∈ M.ring hC β := (hM.par β).1
  have parameter_y_at_least_one : M.par (S.H_dominates_image β) ∈ M.ring hC β := by
    have := (hM.par (S.H_dominates_image β)).1
    rwa [M.module_map_invariance] at this
  have hG := ((T.loc.vertex L Ω F t₀ hB X b S M hM (S.H_dominates_image β).1).1 _ parameter_y_at_least_one.2.2 fun l hl => by
    have := (hM.par (S.H_dominates_image β)).2.1
    by_cases relative_measure_of_cell_submodule : l = 0
    · simp [hl, relative_measure_of_cell_submodule, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at this
    · simp [hl, hC.trivial_on_base _ _ _ l relative_measure_of_cell_submodule] at this).1
  have image_of_X_in_quotient : M.par β = d • (M.par (S.H_dominates_image β))⁻¹ := by
    rw [Algebra.smul_def, ← d2, mul_inv_cancel_right₀ hG.map_ne_zero_2]
  let f : ℤ →₀ Ω := .single 0 e + ∑ k ∈ Finset.range n, (.single (-(k + 1 : ℕ)) (c k * d ^ (k + 1)) +
    .single (k + 1 : ℕ) (c' k))
  have f1 := T.loc.gaussSum L Ω F t₀ hB X b _ _ hG f.support f
  have f2 : ∑ k ∈ f.support, f k • M.par (S.H_dominates_image β) ^ k =
      e • 1 + ∑ k ∈ Finset.range n, (c k • M.par β ^ (k + 1) + c' k • M.par (S.H_dominates_image β) ^ (k + 1)) := by
    refine (Finsupp.linearCombination_apply Ω (v := fun k : ℤ => M.par (S.H_dominates_image β) ^ k) f).symm.trans ?_
    simp only [f, map_add, map_sum, Finsupp.linearCombination_single, zpow_zero, zpow_neg, zpow_natCast, image_of_X_in_quotient, smul_pow,
      mul_smul, inv_pow]
  rw [map_mul, hu.one_relation_implies_val_one, mul_one, ← f2, f1, Finset.sup_le_iff] at hμ
  have parametric_hypotheses_imply_cardinality_bound : ∀ k, b.1 (f k / μ) ≤ 1 := fun k => by
    rw [map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le
    by_cases h : k ∈ f.support
    · exact hμ k h
    · simp [Finsupp.notMem_support_iff.mp h]
  have pair_four_eq_and : f 0 = e := by
    simp only [f, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.finset_sum_apply, add_eq_left]
    exact Finset.sum_eq_zero fun k _ => by
      rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega), add_zero]
  have pair_five_eq_ex : ∀ k ∈ Finset.range n, f (k + 1 : ℕ) = c' k := fun k hk => by
    simp only [f, Finsupp.add_apply, Finsupp.finset_sum_apply]
    rw [Finsupp.single_eq_of_ne (by omega), zero_add, Finset.sum_eq_single_of_mem k hk fun j _ hj => by
      rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega), add_zero],
      Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_same, zero_add]
  refine ⟨((e / μ) • 1 + ∑ k ∈ Finset.range n, (c' k / μ) • M.par (S.H_dominates_image β) ^ (k + 1)) * u,
    (M.ring hC β).mul_mem (add_mem (smul_2 _ (pair_four_eq_and ▸ parametric_hypotheses_imply_cardinality_bound 0) _ (M.ring hC β).one_mem) (sum_mem fun k hk =>
      smul_2 _ (pair_five_eq_ex k hk ▸ parametric_hypotheses_imply_cardinality_bound _) _ (pow_mem parameter_y_at_least_one _))) hu.one_relation_implies_mem, (∑ k ∈ Finset.range n, c k • M.par β ^ k) * u,
    (M.ring hC β).mul_mem (sum_mem fun k _ => smul_2 _ (c1 k).1 _ (pow_mem x1 _)) hu.one_relation_implies_mem, ?_⟩
  rw [← smul_mul_assoc, ← mul_assoc, ← add_mul, smul_add, Finset.smul_sum, Finset.mul_sum, add_assoc,
    ← Finset.sum_add_distrib]
  simp only [smul_smul, mul_div_cancel₀ _ mu_is_nonzero, mul_smul_comm, ← pow_succ', add_comm]

end bounded_height_framework.scheme_height_bounds.Loc
