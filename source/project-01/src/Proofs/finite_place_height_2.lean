import Proofs.good_valuation_transfer
import Proofs.adjoin_rational_ratio
import Proofs.log_height_evaluation
import Proofs.finite_place_norm_bounds
set_option autoImplicit false

namespace ideal_saturation_main_theorems.B
open MvPolynomial
theorem height_bound_finite_place_inequality_holds : height_bound_and_finite_place_inequality := by
  refine ⟨fun K _ _ p τ z h => ?_, fun F _ _ w b h => (mul_le_mul_of_nonneg_right (E291425.finite_place_small_value_bound_derivation_conductor_valuation w h) (Nat.cast_nonneg _)).trans_eq (inv_mul_cancel₀ (zero_lt_one.trans (E291425.finite_place_norm_gt_one_derivation_conductor_valuation w)).ne')⟩
  obtain ⟨a, b, n, rfl⟩ := flattening_exists.isomorphic_extension_criterion h
  obtain ⟨c, hc⟩ := ideal_saturation_main_theorems.log_height_evaluation_bounds.aeval_homogeneous_scaling_independence_valuation (map (algebraMap ℤ ℚ) a)
  obtain ⟨c', hc'⟩ := ideal_saturation_main_theorems.log_height_evaluation_bounds.aeval_homogeneous_scaling_independence_valuation (map (algebraMap ℤ ℚ) b)
  have z : ∀ f : MvPolynomial (Fin p) ℤ, pderiv none (rename some f) = 0 := fun f => pderiv_eq_zero_of_notMem_vars fun m => by simpa using mem_vars_rename _ _ m
  have d : pderiv none (rename some b * X none - rename some a) = rename some b := by simp [z]
  refine ⟨rename some b * X none - rename some a, c + c', ?_, by rwa [d, aeval_rename], fun F _ _ y e m => ?_⟩
  · rw [map_sub, map_mul, aeval_rename, aeval_rename, aeval_X]
    exact sub_eq_zero.2 (mul_div_cancel₀ _ n)
  · rw [d, aeval_rename] at m
    rw [map_sub, map_mul, aeval_rename, aeval_rename, aeval_X, sub_eq_zero, mul_comm, ← eq_div_iff m] at e
    have h1 := hc F (y ∘ some)
    have h2 := hc' F (y ∘ some)
    rw [aeval_map_algebraMap] at h1 h2
    rw [e, Nat.cast_add, add_mul]
    exact (ideal_saturation_main_theorems.log_height_evaluation_bounds.log_height_division_bound _ _).trans (add_le_add h1 h2)
theorem ambient_hypotheses_imply_height_place_bound : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → height_bound_and_finite_place_inequality := fun _ => height_bound_finite_place_inequality_holds

end ideal_saturation_main_theorems.B
