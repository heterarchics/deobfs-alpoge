import Proofs.abelian_variety_heights
import Proofs.iterated_double_exponentiation
set_option autoImplicit false

open theta_abelian_variety_heights.P.iterated_exp_bound in
theorem theta_abelian_variety_heights.P.growack_function_properties_holds : theta_abelian_variety_heights.growack_function_properties := by
  unfold theta_abelian_variety_heights.growack_function_properties theta_abelian_variety_heights.iterated_power_tower_bounded_height_finiteness
  exact ⟨fun _ _ _ _ a b => mono (by omega) (by omega), fun _ _ => le _ _, fun _ _ _ h => factorization_into_roots h (by omega), fun _ _ _ => swap_sum_components _ _ (by omega),
    fun _ a _ p => step_2a5_reduction (by omega) p, fun j R a b => ⟨main_comparison j R, base_case_implies_step (by omega) a b⟩⟩
