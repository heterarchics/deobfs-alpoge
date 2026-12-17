module
public import Proofs.lifting_data_existence
import Proofs.modular_eval_independence
import Proofs.entropy_dependence_restriction
import Proofs.coordinate_dependence_reindex
import Proofs.equidistribution_density
import Proofs.ball_truncation_lattice
import Proofs.kernel_equivariance_local

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

open independent_family_measure measure_minkowski_constructions.equidistribution_zeta_properties in
theorem norm_bound_sqrt_two_log_YN {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Y N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') :
    p_adic_norm_formula (gamma_condition W (coordinate_projection_probabilistic_independence_bounds (three_element_test_set Y N'))) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) ∧
      (∀ v : ℤ, p_adic_norm_formula (gamma_condition W (combined_modular_function_with_weight Y N' v)) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N'))) ∧
      p_adic_norm_formula (indexed_module_construction W (three_element_test_set Y N')) ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N')) := by
  haveI : NeZero Y := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  set V : saturation_set → ZMod Y × ZMod N' × ZMod N' := fun o => (submodule_finite_support_basis Y 0 o, submodule_finite_support_basis N' 1 o, submodule_finite_support_basis N' 2 o) with hV
  have h_reflect_subset : Loc V := by
    have h0 := (modular_update_probability.eval_is_monic (q := Y) (by omega) 0).1
    have h1 := (modular_update_probability.eval_is_monic (q := N') (by omega) 1).1
    have h2 := (modular_update_probability.eval_is_monic (q := N') (by omega) 2).1
    exact h0.pair_height_add (h1.pair_height_add h2)
  have h_r_bound_le_qy : (1 : ℝ) ≤ Y := by exact_mod_cast (by omega : 1 ≤ Y)
  have hN1 : (1 : ℝ) ≤ N' := by exact_mod_cast (by omega : 1 ≤ N')
  have special_repr_impl : H V ≤ 2 * Real.log ((Y : ℝ) * N') := by
    have h := entropy_bound_local h_reflect_subset
    have hc : (Fintype.card (ZMod Y × ZMod N' × ZMod N') : ℝ) = (Y : ℝ) * N' * N' := by
      simp [ZMod.card, mul_assoc]
    rw [hc] at h
    have e1 : Real.log ((Y : ℝ) * N' * N') = Real.log Y + Real.log N' + Real.log N' := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    have e2 : Real.log ((Y : ℝ) * N') = Real.log Y + Real.log N' :=
      Real.log_mul (by positivity) (by positivity)
    rw [e1] at h
    rw [e2]
    nlinarith [Real.log_nonneg h_r_bound_le_qy, Real.log_nonneg hN1]
  have h_mem_t_2 : measurable_wrt (coordinate_projection_probabilistic_independence_bounds (three_element_test_set Y N')) V := by
    intro o o' h
    simp only [hV, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    funext ⟨m, hm⟩
    simp only [three_element_test_set, Finset.mem_insert, Finset.mem_singleton] at hm
    show o m = o' m
    rcases hm with rfl | rfl | rfl
    · rw [modular_update_probability.eval_eq_subst_modular_update_probability (by omega), modular_update_probability.eval_eq_subst_modular_update_probability (by omega)] at h0
      exact (modular_update_probability.extended_ideal_generator _ _).injective h0
    · rw [modular_update_probability.eval_eq_subst_modular_update_probability (by omega), modular_update_probability.eval_eq_subst_modular_update_probability (by omega)] at h1
      exact (modular_update_probability.extended_ideal_generator _ _).injective h1
    · rw [modular_update_probability.eval_eq_subst_modular_update_probability (by omega), modular_update_probability.eval_eq_subst_modular_update_probability (by omega)] at h2
      exact (modular_update_probability.extended_ideal_generator _ _).injective h2
  have hL : ∀ v : ℤ, measurable_wrt (combined_modular_function_with_weight Y N' v) V := by
    intro v o o' h
    simp only [hV, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    simp only [combined_modular_function_with_weight, weighted_index_function_def, difference_index_function_def, inv_apply_2, h0, h1, h2]
  have hT : H (coordinate_projection_probabilistic_independence_bounds (three_element_test_set Y N')) ≤ 2 * Real.log ((Y : ℝ) * N') := (entropy_deterministic_map h_reflect_subset h_mem_t_2).trans special_repr_impl
  refine ⟨?_, fun v => ?_, ?_⟩
  · have e := norm_sq_W_eq_H (W := W) (reindex_is_local (three_element_test_set Y N'))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact hT))
  · have e := norm_sq_W_eq_H (W := W) (h_reflect_subset.pair_relation_base (hL v))
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact (entropy_deterministic_map h_reflect_subset (hL v)).trans special_repr_impl))
  · have e := (satisfies_with_energy (W := W) (three_element_test_set Y N')).2
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [e]; exact hT))

end additive_combinatorics_sieve
