module
public import Proofs.cone_eval_mod_p
public import Proofs.admissible_valuation_limit

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.binomial_matrix_interpolation_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n r : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

theorem nonneg_bilinear_form_under_loc {Γ : Type} {Y : product_finite_type → Γ} (hY : Loc Y) {ξ ζ : linear_recurrence_and_polynomial_bounds p W.M}
    (hξ : ∀ s, stabilizer_of_coloring Y (ξ.support_pair s)) (hζ : ∀ u : W.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 u → 0 ≤ inner_product_form (martingale_type_via_monotone_linear_growth.c_of_sub_eval _ u) ζ) : 0 ≤ inner_product_form ξ ζ := by
  haveI : Infinite (OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hlim := martingale_type_via_monotone_linear_growth.projection_tendsto (ξ := ξ) (η := ζ)
  refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun s => ?_)
  have h1 := martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation (ξ := martingale_type_via_monotone_linear_growth.c_of_sub_eval (chain_threshold_structure.up_one_order_equiv (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p) (ξ.support_pair s)) (η := ζ) (s := s)
  rw [martingale_type_via_monotone_linear_growth.principal_projection_identity] at h1
  exact (hζ _ ((hξ s).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hY)).trans h1

end spectral_character_approximation.cone_evaluation_bounds.binomial_matrix_interpolation_properties
