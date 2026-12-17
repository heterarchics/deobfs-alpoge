module
public import Proofs.witt_vector_divisibility_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_implication_chain_2
open MvPolynomial bounded_height_framework.V.number_field_p_adic_transfer
open bounded_height_framework.V (eval_at_derivation)

theorem eval_specialize_eq_map_eval_trivial : eval_specialize_eq_map_eval := by
  intro γ α R S _ _ f c x g
  induction g using MvPolynomial.induction_on with
  | C a => simp [specialize, eval_at_derivation]
  | add p q hp hq => simp only [specialize, eval_at_derivation, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specialize, eval_at_derivation, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_implication_chain_2
