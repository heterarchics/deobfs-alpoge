import Proofs.transcendence_conditions
import Proofs.transcendence_degree_bounds_3

set_option autoImplicit false
namespace transcendence_main_conjectures.submodule_ideal_and_valuation_bounds
theorem homogeneous_independent_count_bound (pair_eliminate : derivation_frame_existence.primcodable_structure.closure_under_arithmetic) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) : transcendence_main_conjectures.property_with_bound := by
  refine ⟨fun s => s * (s * (s + 1)) ^ s, ((pair_eliminate id _).2 Computable.id ((pair_eliminate _ id).2 ((pair_eliminate id _).2 Computable.id Computable.succ).2.1 Computable.id).2.2.1).2.1, fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D G_composition hs ι _ x l u b J algebraic_dependence_scaling_algebraic_dependence_bounds y _ j ring_int_embedding t mt t' mt'
  have p := derivation_approximation_framework.filtered_submodule_leading_term_transcendence.valuation_log_sup.1 algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.1
  have f := fun m => (main_result_assembly_valuation_subring_algebra_extension_invariance k K fg σ z D G_composition m).1
  by_cases index_three : x b = 0
  · exact index_type_constructor f hs algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.2 (mul_ne_zero algebraic_dependence_scaling_algebraic_dependence_bounds.2.1 one_ne_zero) (p none) (fun i => by simp [y, index_three]) ring_int_embedding mt mt'
  · refine index_type_constructor f hs algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.2 (mul_ne_zero algebraic_dependence_scaling_algebraic_dependence_bounds.2.1 index_three) (p (some b)) (fun i => ?_) ring_int_embedding mt mt'
    rw [mul_assoc, mul_div_cancel₀ _ index_three]
    exact p (some (J i))
end transcendence_main_conjectures.submodule_ideal_and_valuation_bounds
