module

public import Proofs.bounded_extension_property
import Proofs.tensor_rebracket_cover

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace adelic_structure
variable {A : adelic_structure}

structure decomposition_data_submodule_elimination_and_entropy_2 (A : adelic_structure) (ι κ₁ κ₂ μ θ : Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ] where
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
  h_reindex_eq_sum : bounded_equiv e (sub_equiv_congr (sub_equiv_congr (invariant_2 (mapped_sub g S)) (flat (mapped_sub g S))) (matrix_step_filtration_foundations.singletons_iInf U)) = sub_equiv_congr S T

namespace decomposition_data_submodule_elimination_and_entropy_2
variable {ι κ₁ κ₂ μ θ : Type} [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ]
  (c : decomposition_data_submodule_elimination_and_entropy_2 A ι κ₁ κ₂ μ θ)
def modified_energy_functional : ℝ := A.base_generator c.g c.S + A.base_generator (left_inclusion_matrix κ₁ κ₂) (mapped_sub c.g c.S) - finite_strict_complete_distance.log_cubed_bound c.S * c.r - row_support_log_sum c.g -
  ∑ j, Real.binEntropy (finite_strict_complete_distance.log_cubed_bound (c.U j))
theorem quantize_step (q N : ℕ) {α s : ℝ} (h : A.alpha_s_approximation_property (power_two_le_n N c.S) (α - c.r) s) :
    A.alpha_s_approximation_property (power_two_le_n (N * (q + 1)) c.S) α
      ((α - c.r) * (N * finite_strict_complete_distance.log_cubed_bound c.S) + q * (s - N * ∑ j, Real.binEntropy (finite_strict_complete_distance.log_cubed_bound (c.U j))) +
        (q + 1) * N * (A.base_generator c.g c.S + A.base_generator (left_inclusion_matrix κ₁ κ₂) (mapped_sub c.g c.S) - row_support_log_sum c.g)) := by
  have hw : A.sub_module_closure_inductive (mapped_sub c.g c.S) := vanishing_map_forward _ c.word
  have hl := (periodic_orbit_structure.rank_summand_decomposition (mapped_sub c.g c.S)).trans (periodic_orbit_structure.matrix_action_preserves_rank c.inj c.S)
  have hmid := periodic_orbit_structure.partition_entropy_bound c.steps ⟨c.e, c.h_reindex_eq_sum⟩ hl N h
  rw [← periodic_orbit_structure.flat_commutes_smul_distrib, ← periodic_orbit_structure.commutes_smul_distrib] at hmid
  have iterated_cover_step_2 := periodic_orbit_structure.iterated_cover_succ_step (periodic_orbit_structure.smul_distrib_preserves_vanishing N hw) hmid q
  rw [periodic_orbit_structure.log_volume_scales_by_n N hw, ← (periodic_orbit_structure.smul_distrib_equiv N _).sub_equiv_card, periodic_orbit_structure.rank_smul_submodule, periodic_orbit_structure.matrix_action_preserves_rank c.inj] at iterated_cover_step_2
  have e := ((periodic_orbit_structure.smul_distrib_equiv N (mapped_sub c.g c.S)).symm.power_two_le_n (q + 1)).trans (periodic_orbit_structure.sub_equiv_nsmul_nsmul _ _ _)
  refine (periodic_orbit_structure.mulVec_bound_shift c.inj c.word c.bound _ (e.bounded_transfer_along_equiv iterated_cover_step_2)).mono (le_of_eq ?_)
  push_cast
  ring

private theorem geometric_sum_recurrence_growth_bound_iteration_2 (L : ℝ) (k : ℕ) : ∑ j ∈ Finset.range (k + 1), (L - 1) ^ j * L ^ (k + 1 - j) =
    (L - 1) * ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) + L ^ (k + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_sub_add_right, pow_zero, one_mul, Nat.sub_zero, add_left_inj]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem geometric_sum_lower_bound_growth_bound_iteration_2 {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : L = 2 * k) :
    L ^ k * (k / 2) ≤ ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have l_pos : 0 < L := by linarith
  have h (j : ℕ) (hj : j ∈ Finset.range k) : L ^ k / 2 ≤ (L - 1) ^ j * L ^ (k - j) := by
    have hjk := (Finset.mem_range.1 hj).le
    have hb := one_add_mul_le_pow (a := -L⁻¹) (by linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ L)]) j
    have hj2 : (j : ℝ) * L⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ l_pos]
      linarith [(Nat.cast_le (α := ℝ)).2 hjk]
    have e : (L - 1) ^ j * L ^ (k - j) = L ^ k * (1 + -L⁻¹) ^ j := by
      rw [show L - 1 = L * (1 + -L⁻¹) by field_simp; ring, mul_pow, mul_right_comm, ← pow_add,
        Nat.add_sub_cancel' hjk]
    rw [e, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_pos l_pos k).le
  calc L ^ k * (k / 2) = ∑ _j ∈ Finset.range k, L ^ k / 2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum h

set_option linter.unusedVariables false in
theorem fold_list (hc : 0 ≤ c.modified_energy_functional) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (α : ℝ) : A.alpha_s_approximation_property (power_two_le_n (L ^ k) c.S) α
    (α * (L ^ k * finite_strict_complete_distance.log_cubed_bound c.S) + c.modified_energy_functional * ∑ j ∈ Finset.range k, ((L : ℝ) - 1) ^ j * L ^ (k - j)) := by
  obtain ⟨q, rfl⟩ : ∃ q, L = q + 1 := ⟨L - 1, by omega⟩
  induction k generalizing α with
  | zero => exact (alpha_s_approximation_property.constant_coefficient _ α).mono (by rw [periodic_orbit_structure.rank_smul_submodule]; simp)
  | succ k ih =>
    rw [pow_succ (q + 1) k, geometric_sum_recurrence_growth_bound_iteration_2]
    refine (c.quantize_step q _ (ih (α - c.r))).mono ?_
    have hH : 0 ≤ ((q : ℝ) + 1) ^ k * ∑ j, Real.binEntropy (finite_strict_complete_distance.log_cubed_bound (c.U j)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => periodic_orbit_structure.binEntropy_nonneg_of_rank _)
    unfold modified_energy_functional
    push_cast
    rw [pow_succ]
    linarith

theorem defect_nonpositive : c.modified_energy_functional ≤ 0 := by
  by_contra hpos
  have hpos : 0 < c.modified_energy_functional := not_le.1 hpos
  obtain ⟨B, hB⟩ := bounded_extension_exists c.word
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (2 * B / c.modified_energy_functional))
  have transition_matrix_existence : 0 < k := by exact_mod_cast (le_max_left _ _).trans_lt hk
  have hb_cast_k : 2 * B < k * c.modified_energy_functional := (div_lt_iff₀ hpos).1 ((le_max_right _ _).trans_lt hk)
  have h := hB.le _ (c.fold_list hpos.le (2 * k) (by omega) k 0)
  have h' := mul_le_mul_of_nonneg_left (geometric_sum_lower_bound_growth_bound_iteration_2 transition_matrix_existence (L := ((2 * k : ℕ) : ℝ)) (by simp)) hpos.le
  have hL : (0 : ℝ) < ((2 * k : ℕ) : ℝ) ^ k := by positivity
  rw [Nat.cast_pow] at h
  nlinarith

end decomposition_data_submodule_elimination_and_entropy_2

end adelic_structure
end entropy_decomposition_determinant
