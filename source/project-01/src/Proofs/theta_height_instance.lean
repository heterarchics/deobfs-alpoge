import Proofs.span_submodule_heights
import Proofs.valuation_det_bounds
set_option autoImplicit false

namespace theta_abelian_variety_heights.P
theorem precompose_injective : theta_abelian_variety_heights.log_determinant_comparison_inequality := by
  intro v r r' A A' S T l l' α α' d d' t integral_operator_analytic h h' α0 b
  have n : ∀ (B : Matrix (Fin r) (Fin r) Q) i j, v (B i j) ≤ valuation_subring_not_mem_iff v (B i) := fun B i j => le_ciSup (f := fun j => v (B i j)) (Finite.bddAbove_range _) j
  by_cases u : IsNonarchimedean v
  · exact finite_preimage_x.from_avg v (w := fun _ => 1) (fun _ => zero_le_one) (finite_preimage_x.nonarchimedean_valuation_sum_bound v u) (fun _ => by rw [wt, if_pos u, one_pow, mul_one]) (n A) (n A') d d' t integral_operator_analytic h h' α0 b
  · exact finite_preimage_x.from_avg v (w := fun m => m) (fun _ => Nat.cast_nonneg _) (finite_preimage_x.arr_2 v) (fun q => by
      rw [wt, if_neg u]
      exact_mod_cast finite_preimage_x.le_of_le_default q) (n A) (n A') d d' t integral_operator_analytic h h' α0 b
end theta_abelian_variety_heights.P
