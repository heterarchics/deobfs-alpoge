import Proofs.teichmuller_witt_eval
import Proofs.witt_vector_evaluation_scaling

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_3 (index_type_v1 zero_label entropy_bound_function witt_frobenius_correction_poly witt_algebra_map ev_substitution_composition witt_truncate_ev_congruence invertibility_truncated_component)

theorem teichmuller_weighted_evaluation_identity : teichmuller_weighted_eval_identity := by
  intro ι s n k τ p _ P x v _ hx boolean_component_weight
  rw [show witt_algebra_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.positive_valuation_set p) n k τ P =
      ev (probabilistic_independence_bounds.positive_valuation_set p) (fun _ : ι => n) (fun l => teichm_ller_lift p (fun _ : index_type_v1 ι Unit s => n) (probabilistic_independence_bounds.positive_valuation_set p) (Sum.inl l) *
        witt_frobenius_correction_poly (ι := ι) (φ := Unit) (s := s) p (probabilistic_independence_bounds.positive_valuation_set p) n (entropy_bound_function n k τ l)) P from rfl, ev_substitution_composition]
  refine witt_truncate_ev_congruence (fun l => ?_) P
  obtain ⟨b, hb1, hb2⟩ := invertibility_truncated_component (n := n) k τ x hx l
  have hinv : WittVector.truncate n v ^ entropy_bound_function n k τ l * WittVector.truncate n (x zero_label) ^ entropy_bound_function n k τ l = 1 := by
    rw [← mul_pow, ← map_mul, boolean_component_weight, map_one, one_pow]
  have hb : b = WittVector.truncate n v ^ entropy_bound_function n k τ l := by
    calc b = (WittVector.truncate n v ^ entropy_bound_function n k τ l * WittVector.truncate n (x zero_label) ^ entropy_bound_function n k τ l) * b := by
          rw [hinv, one_mul]
      _ = WittVector.truncate n v ^ entropy_bound_function n k τ l := by rw [mul_assoc, hb2, mul_one]
  change WittVector.truncate n (WittVector.map _ _) = _
  rw [hb1, hb, map_mul, map_pow, mul_comm]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3
