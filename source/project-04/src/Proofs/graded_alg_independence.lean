import Proofs.valuation_covering_conditions
import Proofs.transcendence_degree_bounds

set_option autoImplicit false
namespace transcendence_main_conjectures.submodule_ideal_and_valuation_bounds.W
open transcendence_main_conjectures.W
theorem encard_cover_bound (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) : transcendence_main_conjectures.W.parametric_abhyankar_scholch := by
  refine ⟨fun s => s * (s * (s + 1)) ^ s, fun s => bounded_by_m.mono (j := 4) (.mul .le_of_le_R (.pow (.mul .le_of_le_R (.step_succ .le_of_le_R)) .le_of_le_R)), fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D teichmuller_rep_eval hs ι _ x l u b J algebraic_dependence_scaling_algebraic_dependence_bounds y _ j ring_int_embedding t mt t' mt'
  have p := derivation_approximation_framework.filtered_submodule_leading_term_transcendence.valuation_log_sup.1 algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.1
  have f := fun m => (main_result_assembly_valuation_subring_algebra_extension_invariance k K fg σ z D teichmuller_rep_eval m).1
  by_cases index_three : x b = 0
  · exact combined_construction f hs algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.2 (mul_ne_zero algebraic_dependence_scaling_algebraic_dependence_bounds.2.1 one_ne_zero) (p none) (fun i => by simp [y, index_three]) ring_int_embedding mt mt'
  · refine combined_construction f hs algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.2 (mul_ne_zero algebraic_dependence_scaling_algebraic_dependence_bounds.2.1 index_three) (p (some b)) (fun i => ?_) ring_int_embedding mt mt'
    rw [mul_assoc, mul_div_cancel₀ _ index_three]
    exact p (some (J i))
end transcendence_main_conjectures.submodule_ideal_and_valuation_bounds.W
