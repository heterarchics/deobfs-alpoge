module
public import Proofs.witt_vector_divisibility_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_valuation_extension_main_theorems
open MvPolynomial bounded_height_framework_2.V.number_field_p_adic_transfer
open bounded_height_framework_2.V (ring_hom_from_pq)

theorem eval_specialize_eq_map_eval_trivial : eval_specialize_eq_map_eval := by
  intro γ α R S _ _ f c x g
  induction g using MvPolynomial.induction_on with
  | C a => simp [specialize, ring_hom_from_pq]
  | add p q hp hq => simp only [specialize, ring_hom_from_pq, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specialize, ring_hom_from_pq, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

end bounded_height_framework_2.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_valuation_extension_main_theorems
