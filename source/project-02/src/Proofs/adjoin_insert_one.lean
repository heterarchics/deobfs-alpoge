import Proofs.nonarch_valuation_classes

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.binary_tree

open Filter IntermediateField
open scoped Pointwise Classical

namespace adjoin_insert_one_x

theorem adjoin_insert_one_eq_adjoin_kahler_differential_scheme_theory {K : Type} [Field K] [CharZero K] (s : Set K) :
    adjoin ℚ (insert 1 s) = adjoin ℚ s := by
  apply le_antisymm
  · rw [adjoin_le_iff]
    rintro x (rfl | hx)
    · exact one_mem _
    · exact subset_adjoin _ _ hx
  · exact adjoin.mono _ _ _ (Set.subset_insert _ _)

end adjoin_insert_one_x

theorem prop_implication_chain_a_holds : implication_chain_b_valuation_norm_height_bounds := by
  intro _ halg h_alg_intro I U K _ _ _ φ κ _ a hφ ha ι _ c
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite ι
  obtain ⟨h1, h2, h3⟩ := h_alg_intro I U K φ κ a hφ ha
  set H : Finset K := insert 1 (Finset.univ.image a) with hH
  set S : Finset K := insert 1 (Finset.univ.image c) with hS
  have one_le_h : (1 : K) ∈ H := Finset.mem_insert_self _ _
  have hS1 : (1 : K) ∈ S := Finset.mem_insert_self _ _
  have hE : adjoin ℚ (H : Set K) = adjoin ℚ (Set.range a) := by
    rw [← adjoin_insert_one_x.adjoin_insert_one_eq_adjoin_kahler_differential_scheme_theory (Set.range a)]
    congr 1
    simp [H]
  have h_analytic_on_nhd_2 : Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K := hE ▸ ha
  obtain ⟨f, n, hf, hdom⟩ := halg K H S one_le_h h_analytic_on_nhd_2
  have gen_preservation_2 : ∃ s ∈ H, s ≠ 0 := ⟨1, one_le_h, one_ne_zero⟩
  have h_exists_nonzero : ∃ s ∈ S, s ≠ 0 := ⟨1, hS1, one_ne_zero⟩
  have h_exists_alpha : ∀ k : ℕ, ∃ s ∈ H ^ k, s ≠ 0 := fun k => ⟨1 ^ k, Finset.pow_mem_pow one_le_h, by simp⟩
  have h_nonzero_elem_2 : ∃ s ∈ {f} * S, s ≠ 0 :=
    ⟨f * 1, Finset.mul_mem_mul (Finset.mem_singleton_self f) hS1, by simpa using hf⟩
  have house_pow_le_pow_house : ∀ k : ℕ, ∀ᶠ i in U, has_transition (φ i) (H ^ k) = k * has_transition (φ i) H := by
    intro k
    induction k with
    | zero => exact Eventually.of_forall fun i => by rw [pow_zero, ← Finset.singleton_one, h2]; simp
    | succ k ih =>
      filter_upwards [(h1 (H ^ k) H (h_exists_alpha k) gen_preservation_2).1, ih] with i hi hik
      rw [pow_succ, hi.2, hik]
      push_cast
      ring
  obtain ⟨C, hC⟩ := (h1 ({f} * S) (H ^ n) h_nonzero_elem_2 (h_exists_alpha n)).2 hdom
  refine ⟨n + |C|, ?_⟩
  filter_upwards [hC, house_pow_le_pow_house n, (h1 {f} S ⟨f, Finset.mem_singleton_self f, hf⟩ h_exists_nonzero).1,
    (h1 H H gen_preservation_2 gen_preservation_2).1, h3 κ a, h3 ι c] with i h_coeff_bound_13 hni bilinear_form_action_on_f_i h_alg_indep_apply h_def_eq hSt
  rw [bilinear_form_action_on_f_i.2, h2, zero_add, hni, hSt, h_def_eq] at h_coeff_bound_13
  rw [h_def_eq] at h_alg_indep_apply
  have h0 := h_alg_indep_apply.1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [abs_nonneg C, le_abs_self C, mul_nonneg (abs_nonneg C) h0, mul_nonneg hn h0]

end bounded_height_framework.scheme_height_bounds.binary_tree
