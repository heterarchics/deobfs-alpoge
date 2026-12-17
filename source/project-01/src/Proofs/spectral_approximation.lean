import Proofs.spectral_sl2_triple
import Proofs.linear_map_asymptotics

set_option autoImplicit false

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem spectral_axioms_imply_differentiable_approximation : spectral_decomposition_axioms → differentiable_idempotent_approximation := by
  intro pl B _ _ _ A _ _ _ n O N θ θ' mv k s hs
  obtain ⟨o, -, -, -, -, -, x, y, -⟩ := (pl A n (N s)).2.2.1 (mv.subring_of_pairs s hs)
  have e : ∀ T : A, Polynomial.aeval T (∑ j ∈ Finset.range k, Lagrange.basis (Finset.range (n + 1)) (pair_index_to_nat n) j) = to_module_map n k T := fun T => map_sum _ _ _
  refine (coeff_map_ideal_image.height_aeval_T (N := N) ((coeff_map_ideal_image.linear_map_preserves_reduction (θ s) s).sub (coeff_map_ideal_image.P_monotone_decreasing (θ' s) s)) ((mv.deriv s hs).congr_left fun t => ?_)
    (∑ j ∈ Finset.range k, Lagrange.basis (Finset.range (n + 1)) (pair_index_to_nat n) j)).congr_left fun t => ?_
  · rw [coeff_map_ideal_image.wt (mv.wt s hs _).1 (mv.wt s hs _).2]
  · obtain ⟨x0, x1, -⟩ := x _ (mv.wt s hs (t - s)).1
    obtain ⟨residual_vector, parameter_y_at_least_one, -⟩ := y _ (mv.wt s hs (t - s)).2
    rw [e, e, coeff_map_ideal_image.adjoin_algebraic_of_algebraically_independent (fun j => probability_x n j (N s)) _ _ o x0 x1 residual_vector parameter_y_at_least_one k (P := to_module_map n k (N s)) rfl]

end ideal_saturation_main_theorems.spectral_sl2_analytic
