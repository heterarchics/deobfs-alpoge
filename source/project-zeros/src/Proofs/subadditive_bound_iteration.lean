module

public import Proofs.subadditive_boundedness
import Proofs.submodule_pair_triple_ops

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3}

structure decomposition_data_submodule_elimination_and_entropy_3 (A : matroid_structure_entropy_decomposition_determinant_3) (ι κ₁ κ₂ μ θ : Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ]
    [Fintype θ] where
  S : A.M.Sub ι
  word : A.sub_module_closure_inductive S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  r : ℝ
  bound : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r
  U : μ → A.M.Sub Unit
  steps : ∀ j, U j ∈ A.step_family
  T : A.M.Sub θ
  e : (κ₁ ⊕ κ₂) ⊕ μ ≃ ι ⊕ θ
  h_reindex_eq_sum : equiv_index e (add_bounded_sub_properties (add_bounded_sub_properties (submodule_map_sum_elim_zero (g_S_bound g S)) (flat (g_S_bound g S))) (matrix_step_filtration_foundations.singletons_iInf U)) = add_bounded_sub_properties S T

namespace decomposition_data_submodule_elimination_and_entropy_3
variable {ι κ₁ κ₂ μ θ : Type} [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ]
  (c : decomposition_data_submodule_elimination_and_entropy_3 A ι κ₁ κ₂ μ θ)
def defect_term : ℝ := A.delta_i c.g c.S + A.delta_i (left_inclusion_matrix κ₁ κ₂) (g_S_bound c.g c.S) - finite_strict_complete_distance.is_pow_of_succ c.S * c.r - row_support_log_sum c.g -
  ∑ j, Real.binEntropy (finite_strict_complete_distance.is_pow_of_succ (c.U j))
theorem quantize_step (q N : ℕ) {α s : ℝ} (h : A.sub_additive_bound (nsmul_2 N c.S) (α - c.r) s) :
    A.sub_additive_bound (nsmul_2 (N * (q + 1)) c.S) α
      ((α - c.r) * (N * finite_strict_complete_distance.is_pow_of_succ c.S) + q * (s - N * ∑ j, Real.binEntropy (finite_strict_complete_distance.is_pow_of_succ (c.U j))) +
        (q + 1) * N * (A.delta_i c.g c.S + A.delta_i (left_inclusion_matrix κ₁ κ₂) (g_S_bound c.g c.S) - row_support_log_sum c.g)) := by
  have hw : A.sub_module_closure_inductive (g_S_bound c.g c.S) := good_closed_under_matrix_map _ c.word
  have hmid := submodule_equiv_and_matrix.entropy_subtraction_pair c.steps ⟨c.e, c.h_reindex_eq_sum⟩
    (by rw [submodule_equiv_and_matrix.card_sum_decompose, submodule_equiv_and_matrix.height_preimage_invariant c.inj]) N h
  rw [← submodule_equiv_and_matrix.flat_expand_eq, ← submodule_equiv_and_matrix.expand_eq] at hmid
  have hs := submodule_equiv_and_matrix.iterate_contains_succ (submodule_equiv_and_matrix.expand_preserves_property N hw) hmid q
  rw [submodule_equiv_and_matrix.dimension_expand_scales N hw, ← (submodule_equiv_and_matrix.flat_expand_commute N _).card_eq_of_equiv_x, submodule_equiv_and_matrix.card_pow_eq_mul,
    submodule_equiv_and_matrix.height_preimage_invariant c.inj] at hs
  have hg := submodule_equiv_and_matrix.mulvec_shift_bound c.inj c.word c.bound (N * (q + 1))
    ((((submodule_equiv_and_matrix.flat_expand_commute N _).symm.nsmul_2 (q + 1)).trans
      (submodule_equiv_and_matrix.sub_mul_pow_mul (q + 1) N _)).rank_bound_transfer_across_equivalence hs)
  refine hg.mono (le_of_eq ?_)
  push_cast
  ring

private theorem geometric_sum_recurrence_growth_bound_iteration_3 (L : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (L - 1) ^ j * L ^ (k + 1 - j) =
    (L - 1) * ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) + L ^ (k + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_sub_add_right]
    ring
  · simp

private theorem geometric_sum_lower_bound_growth_bound_iteration_3 {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : L = 2 * k) :
    L ^ k * (k / 2) ≤ ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have l_pos : 0 < L := by rw [hL]; linarith
  have hp : 0 < L ^ k := pow_pos l_pos k
  calc L ^ k * (k / 2) = ∑ _j ∈ Finset.range k, L ^ k / 2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun j hjm => ?_
  have hjk := (Finset.mem_range.1 hjm).le
  have hj : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hb := one_add_mul_le_pow (a := -1 / L) (by rw [le_div_iff₀ l_pos]; rw [hL]; linarith) j
  have he : (L - 1) ^ j * L ^ (k - j) = L ^ k * (1 + -1 / L) ^ j := by
    rw [show L ^ k = L ^ j * L ^ (k - j) by rw [← pow_add, Nat.add_sub_cancel' hjk],
      show (1 + -1 / L) = (L - 1) / L by field_simp; try ring, div_pow]
    field_simp
    try ring
  have h_s_lt_j_plus_l : (j : ℝ) * (-1 / L) ≥ -1 / 2 := by
    rw [ge_iff_le, mul_div_assoc', le_div_iff₀ l_pos]; rw [hL]; linarith
  rw [he]
  nlinarith

set_option linter.unusedVariables false in
theorem fold_list (hc : 0 ≤ c.defect_term) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (α : ℝ) :
    A.sub_additive_bound (nsmul_2 (L ^ k) c.S) α (α * (L ^ k * finite_strict_complete_distance.is_pow_of_succ c.S) +
      c.defect_term * ∑ j ∈ Finset.range k, ((L : ℝ) - 1) ^ j * L ^ (k - j)) := by
  induction k generalizing α with
  | zero =>
    refine (sub_additive_bound.sub_additive_bound_linear (nsmul_2 (L ^ 0) c.S) α).mono (le_of_eq ?_)
    rw [submodule_equiv_and_matrix.card_pow_eq_mul]
    simp
  | succ k ih =>
    have h := c.quantize_step (L - 1) (L ^ k) (ih (α - c.r))
    rw [Nat.sub_add_cancel hL, ← pow_succ] at h
    refine h.mono ?_
    have hH : 0 ≤ ∑ j, Real.binEntropy (finite_strict_complete_distance.is_pow_of_succ (c.U j)) :=
      Finset.sum_nonneg fun j _ => submodule_equiv_and_matrix.bin_entropy_nonneg_of_sub_unit _
    rw [geometric_sum_recurrence_growth_bound_iteration_3]
    push_cast [Nat.cast_sub hL, pow_succ]
    unfold defect_term
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ L ^ k) hH]

theorem evaluate_at_flat_nonpositive : c.defect_term ≤ 0 := by
  by_contra! hpos
  obtain ⟨B, hB⟩ := bounded_exists c.word
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * B / c.defect_term)
  rw [div_lt_iff₀ hpos] at hk
  have hr := hB.le _ (c.fold_list hpos.le (2 * (k + 1)) (by omega) (k + 1) 0)
  have hs := geometric_sum_lower_bound_growth_bound_iteration_3 (by omega : 0 < k + 1) (L := ((2 * (k + 1) : ℕ) : ℝ)) (by push_cast; ring)
  push_cast at hr hs
  have hp : (0 : ℝ) < (2 * (k + 1)) ^ (k + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs hpos.le, mul_lt_mul_of_pos_left hk hp, mul_pos hp hpos]

end decomposition_data_submodule_elimination_and_entropy_3

end matroid_structure_entropy_decomposition_determinant_3
end entropy_decomposition_determinant
