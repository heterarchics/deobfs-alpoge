import Proofs.counting_additivity
import Proofs.matrix_row_update_invariance

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace additivity_of_counting_property

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem additive_in_second_argument_inner_product_bilinear_additivity_2 {n : ℕ} (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ) (a b : σ × Fin n → ℝ≥0) :
    top_bot_entropy_difference κ top bot (a + b) = top_bot_entropy_difference κ top bot a + top_bot_entropy_difference κ top bot b := by
  unfold top_bot_entropy_difference
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [measure_minkowski_constructions.lift_sum_formula, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
  ring

theorem zeta_inner_product_additive {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ξ : encoding_function_type W n} {κ : ℝ} {ζ : greedy_basis_inductive W n}
    (hR : encoding_properties ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    {Z : A → saturation_set → ZMod (p ^ n)} {w : Matrix σ A (witt_vector_over_Zp p)} (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) (hw : matrix_factorization_of_submodule w)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) :
    fin_sum_inclusion (ξ Z w a) (ξ Z w (b₁ + b₂)) = fin_sum_inclusion (ξ Z w a) (ξ Z w b₁) + fin_sum_inclusion (ξ Z w a) (ξ Z w b₂) := by
  rw [hR.gram Z w a _ one_point_weighted_sum_probabilistic_independence_bounds hw, hR.gram Z w a _ one_point_weighted_sum_probabilistic_independence_bounds hw, hR.gram Z w a _ one_point_weighted_sum_probabilistic_independence_bounds hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem invariant_2 {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ξ : encoding_function_type W n} {κ : ℝ} {ζ : greedy_basis_inductive W n}
    (hR : encoding_properties ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    {Z : A → saturation_set → ZMod (p ^ n)} {w : Matrix σ A (witt_vector_over_Zp p)} {top bot : B → σ} {k : ℕ} {N : Fin k → ℤ} {s : witt_vector_over_Zp p}
    {a b₁ b₂ : σ × Fin n → ℝ≥0} {c₁ c₂ : matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth (matrix_step_filtration_foundations.chain_threshold_structure.main_conclusion_under_induction (probabilistic_independence_bounds.positive_valuation_set p) p) W.M}
    (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) (hw : matrix_factorization_of_submodule w) (hinj : Function.Injective (Sum.elim top bot))
    (h₁ : fiber_degree_bound_structure ξ κ Z w top bot N s a b₁ c₁) (h₂ : fiber_degree_bound_structure ξ κ Z w top bot N s a b₂ c₂) :
    fin_sum_inclusion c₁ c₂ = ∑ x, ∑ y, (b₁ x : ℝ) * measure_minkowski_constructions.inner_product_of_Z_up σ n κ x y * b₂ y := by
  have hlim := (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.projection_tendsto c₁ c₂).comp
    (OnePoint.coe_injective (X := probabilistic_independence_bounds.positive_valuation_set p)).tendsto_cofinite
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [h₁.lifted_polynomial, h₂.lifted_polynomial] with t e₁ e₂
  simp only [Function.comp_apply, e₁, e₂]
  exact (hR.gram _ _ _ _ one_point_weighted_sum_probabilistic_independence_bounds (canonical_bound_property.matrix_construction_preserves_property hinj _ hw)).symm

end additivity_of_counting_property

theorem instance_fiber_degree_bound_chain_3 : additivity_of_counting_property := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b₁ b₂ c₁ c₂ one_point_weighted_sum_probabilistic_independence_bounds hw hinj hN h₁ h₂
  have hfr : ∀ x, matrix_factorization_of_submodule (matrix_sum_elim_construction top bot x w) := fun x => canonical_bound_property.matrix_construction_preserves_property hinj x hw
  have hip := additivity_of_counting_property.invariant_2 hR one_point_weighted_sum_probabilistic_independence_bounds hw hinj h₁ h₂
  have height_product_bound_height_invariance_and_dependence : ∀ t x, c₁.box_sum_over_finite_set t = ξ Z (matrix_sum_elim_construction top bot x w) b₁ → c₂.box_sum_over_finite_set t = ξ Z (matrix_sum_elim_construction top bot x w) b₂ →
      (c₁ ⊞₂ c₂).box_sum_over_finite_set t = ξ Z (matrix_sum_elim_construction top bot x w) (b₁ + b₂) := by
    intro t x e₁ e₂
    rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.map_add_under_bound c₁ c₂ t (le_of_eq (by rw [e₁, e₂, hip, hR.gram _ _ _ _ one_point_weighted_sum_probabilistic_independence_bounds (hfr x)])), e₁, e₂,
      hR.add _ _ _ _ one_point_weighted_sum_probabilistic_independence_bounds (hfr x)]
  refine ⟨h₁.fin.box h₂.fin, height_product_bound_height_invariance_and_dependence _ _ h₁.fib h₂.fib, ?_, ?_⟩
  · filter_upwards [h₁.lifted_polynomial, h₂.lifted_polynomial] with t e₁ e₂ using height_product_bound_height_invariance_and_dependence _ _ e₁ e₂
  · have existence_special_eigenvector : Function.Injective fun v => embed_zmod_to_algebraic_closure (N v : ZMod p) := fun u v h =>
      hN (RingHom.injective _ (OnePoint.coe_injective h))
    have hD : ∀ c : matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth (matrix_step_filtration_foundations.chain_threshold_structure.main_conclusion_under_induction (probabilistic_independence_bounds.positive_valuation_set p) p) W.M,
        matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration (Finset.univ.map ⟨_, existence_special_eigenvector⟩)
          (Function.extend (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p))
            (fun v => ξ Z (matrix_sum_elim_construction top bot (N v : witt_vector_over_Zp p) w) a) fun _ => 0) c =
        ∑ v, c.derivation_image (embed_zmod_to_algebraic_closure (N v : ZMod p)) (ξ Z (matrix_sum_elim_construction top bot (N v : witt_vector_over_Zp p) w) a) - c.digit_weighted_with_piecewise_gamma := by
      intro c
      rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.filtered_ring_structure_witt_verschiebung_filtration, Finset.sum_map]
      refine congrArg (· - c.digit_weighted_with_piecewise_gamma) (Finset.sum_congr rfl fun v _ => ?_)
      exact congrArg (fun y => matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.derivation_image _ y c) (existence_special_eigenvector.extend_apply _ (fun _ => 0) v)
    have hsup := matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.superadditive (Finset.univ.map ⟨_, existence_special_eigenvector⟩)
      (Function.extend (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p))
        (fun v => ξ Z (matrix_sum_elim_construction top bot (N v : witt_vector_over_Zp p) w) a) fun _ => 0) h₁.fin h₂.fin
    rw [hD, hD, hD] at hsup
    have e₁ := h₁.deg
    have e₂ := h₂.deg
    rw [additivity_of_counting_property.additive_in_second_argument_inner_product_bilinear_additivity_2, Finset.sum_congr rfl fun v _ => additivity_of_counting_property.zeta_inner_product_additive hR one_point_weighted_sum_probabilistic_independence_bounds (hfr _) a b₁ b₂,
      Finset.sum_add_distrib]
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
