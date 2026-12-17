module
public import Proofs.witt_vector_approximation_2
import Proofs.witt_vector_matrix_action

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.witt_approximation_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem implied_property_from_hypotheses (hL : weight_bound_condition) (hD : normalized_weight_identity) : inductive_step_witt_approximation_core := by
  intro q c m l hc p _ K _ _ _ θ r T hr hT
  obtain ⟨P, hP⟩ := hc p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (fun v => companion_matrix_2x2 (θ v))
  obtain ⟨Q, rfl⟩ := matrix_witt_frobenius_action.renaming_preserves hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have valuation_subring_integral_2 : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), ?_⟩
  simp only [intersection_submodule_height_bound_framework_4, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨mem_closed_sublevel_iff.2 fun a ha => ?_, fun v e he positive_definite_lattice_reduction_holds => ?_⟩
  · have hinj : Function.Injective fun v : tree_node_tree_pullback_submodule (const_fin_fun 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hP.deg _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [hD, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · simp only [evaluation_submodule_height_bound_framework_4, Submodule.mem_iInf, Submodule.mem_comap]
    intro I
    refine (mem_restrictSupport_iff K).2 fun a ha => ?_
    have h := hL p K m q θ _ _ _ Q hP v e (Nat.not_dvd_of_pos_of_lt he (positive_definite_lattice_reduction_holds.trans_lt hr)) I a ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg valuation_subring_integral_2 (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change _ ≤ _
    rw [matrix_witt_frobenius_action.valuation_weight_formula, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end bounded_height_framework.height_bound_framework.witt_approximation_core
