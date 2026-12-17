import Proofs.manin_height_bound
import Proofs.degree_bound_preservation
import Proofs.coefficient_norm_properties
import Proofs.finite_support_height
import Proofs.transcendence_degree_bound
import Proofs.basis_enumeration_decomposition
import Proofs.derivation_det_expansion
import Proofs.truncation_prime_ideal

namespace bounded_height_framework.transcendence_height_bound_framework
open bounded_height_framework.V bounded_height_framework.height_bound_valuation_framework bounded_height_framework.transcendence_degree_height_bounds

theorem error_bound_composition {A : ℕ → ℕ} {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (h : height_bound_counting_lift.height_bound_with_linear_coefficient (fun _ P m f => ∀ i, valuation_ring_condition_height_bound_valuation_framework P m 0 (f i)) A e err) :
    height_bound_framework_transcendence_height_bound_framework (fun g => e ((g + 2) ^ 6)) fun g => err ((g + 2) ^ 6) :=
  main_algorithmic_consequence_transcendence_height_bound_framework_2 height_bound_specialization.prime_condition_holds height_bound_specialization.model_condition_main height_bound_specialization.instance_height_bound_specialization
    (main_nonvanishing_implication construct_algebraic_independence_data.charpoly) (fun _ _ => pair_property_implies_good) A e err h

theorem height_bound_instance_linear_degree : height_bound_instance_linear := by
  have lang := error_bound_conclusion_b_transcendence_degree_height_bounds_2
  unfold error_bound_conclusion_b_transcendence_degree_height_bounds_3 height_bound_valuation_framework.counting_bound_ratio_form at lang
  have h := error_bound_composition lang
  beta_reduce at h
  exact h

theorem height_bound_multivariable_instance_transcendence_height_bound_framework_3 : height_bound_multivariable_instance_transcendence_height_bound_framework_2 := holds_transcendence_height_bound_framework_2 construct_algebraic_independence_data.option_eval_helper _ _ height_bound_roth_theorem.explicit_diophantine_bound_lemma

end bounded_height_framework.transcendence_height_bound_framework
