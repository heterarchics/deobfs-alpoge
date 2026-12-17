module
public import Proofs.derivative_constraint_submodule
public import Auxiliary.finsupp_poly_embedding
public import Auxiliary.adjusted_weight_filtration
import Proofs.witt_vector_matrix_action

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

theorem witt_vector_matrix_bound : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r T : ℕ), r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ is_pi_partial_homeomorph p K m r l T s₀ := by
  obtain ⟨c, hc⟩ := valuation_weight_filtration.witt_vector_matrix_bound 2 3
  refine ⟨c + 2, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ K _ _ _ r T hr hT => ?_⟩
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (matrix_witt_frobenius_action.matrix_family_A (WittVector p K))
  obtain ⟨Q, rfl⟩ := matrix_witt_frobenius_action.renaming_preserves hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have valuation_subring_integral : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), mem_iff_conjunction.2 ⟨fun i => mem_closed_sublevel_iff.2 fun a ha => ?_, ?_⟩⟩
  ·
    have homogeneous_poly_norm_bound_variety_ideal_tools := hP.up 0 i
    rw [show matrix_witt_frobenius_action.matrix_family_A (WittVector p K) 0 = 1 from rfl, valuation_weight_filtration.mulVec_one_x, valuation_weight_filtration.ev_teichmuller_id] at homogeneous_poly_norm_bound_variety_ideal_tools
    have hinj : Function.Injective fun v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := homogeneous_poly_norm_bound_variety_ideal_tools _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [matrix_witt_frobenius_action.singleton_weight_formula_matrix_witt_frobenius_action, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  ·
    intro v e he positive_definite_lattice_reduction_holds
    refine mem_derivative_constraint_iff.2 fun I a ha => ?_
    have h := matrix_witt_frobenius_action.support_bound_witt_vector hP v (Nat.not_dvd_of_pos_of_lt he (positive_definite_lattice_reduction_holds.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg valuation_subring_integral (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change _ ≤ _
    rw [matrix_witt_frobenius_action.valuation_weight_formula, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
