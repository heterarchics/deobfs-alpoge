import Proofs.schwarz_lemma_contradiction
import Proofs.tensor_adjoin_reduced

open bounded_height_framework.main_multivariable_approximation.tensor_product_denominator_clearing

namespace bounded_height_framework.main_multivariable_approximation

theorem density_to_linear_independence_implication_main_multivariable_approximation_3 : density_to_linear_independence_implication_main_multivariable_approximation_2 := by
  intro hD k K κ ι _ _ _ _ _ _ _ n ξ t Δ Z c F G B morphism_evaluation_at_points hc hB a1 O hO
  classical
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  obtain ⟨a0, -, ha0⟩ :=
    Finset.exists_max_image Finset.univ (fun a => O.valuation (eval_poly_at_point_lift_preservation_main_theorems ξ t (F a)))
    ⟨a1, Finset.mem_univ _⟩
  obtain ⟨ring_int_embedding⟩ := ‹Nonempty κ›
  have hlt : ∀ j, O.valuation (eval_poly_at_point_lift_preservation_main_theorems ξ t (G j)) < O.valuation (eval_poly_at_point_lift_preservation_main_theorems ξ t (F a0)) :=
    fun j => (kernel_nonzero j).trans_le (ha0 a1 (Finset.mem_univ _))
  have cons_le_sum_pairs : O.valuation (eval_poly_at_point_lift_preservation_main_theorems ξ t (F a0)) ≠ 0 := ne_bot_of_gt (hlt ring_int_embedding)
  have rational_in_zmultiples_implies_zero : eval_poly_at_point_lift_preservation_main_theorems ξ t (F a0) ≠ 0 := fun h0 => cons_le_sum_pairs (by rw [h0, map_zero])
  refine schwarz_lemma_contradiction hD (fun B _ _ _ _ => tensor_product_k_complex_B_is_reduced k B) morphism_evaluation_at_points hc hB O hO a0 rational_in_zmultiples_implies_zero
    (fun a => ?_) (fun j => ?_)
  · rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (ha0 a (Finset.mem_univ _)) zero_le
  · rw [map_div₀]
    exact (div_lt_one₀ (pos_iff_ne_zero.2 cons_le_sum_pairs)).2 (hlt j)

end bounded_height_framework.main_multivariable_approximation
