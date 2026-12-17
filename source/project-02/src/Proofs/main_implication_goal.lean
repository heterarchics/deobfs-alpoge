import Proofs.approximation_main_framework
import Proofs.bound_expression_positivity
import Proofs.complexity_bound_params
import Proofs.volume_estimate

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.main_theorem_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup bounded_height_framework.algebraic_number_theory_minkowski

theorem main_implication_goal_public : main_implication_goal := by
  intro construction_bound ι _ _ dep n k kernel_nonzero not_indep_x hι hn
  have hnum : E.pair_correlation_complexity.quantity_comparison_property := E.pair_correlation_complexity.main_result_12 E.pair_correlation_complexity.epsilon_bound_polynomial_property
  have hk : 1 ≤ k := le_trans (Fintype.card_pos_iff.2 kernel_nonzero) hι
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := kernel_nonzero
    exact le_trans (not_indep_x l).1 (not_indep_x l).2
  have : Nonempty (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) := by
    obtain ⟨l⟩ := kernel_nonzero
    exact ⟨⟨(l, 0), (not_indep_x l).1⟩⟩
  have hb1 : 1 ≤ E.pair_correlation_complexity.count_in_set dep := Fintype.card_pos
  have h_dim_bound : E.pair_correlation_complexity.count_in_set dep ≤ k ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (not_indep_x β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.pair_correlation_complexity.count_in_set dep ≤ Fintype.card ι * n := h
      _ ≤ k * k := Nat.mul_le_mul hι hn
      _ = k ^ 2 := (sq k).symm
  have add_order_eq_n : ∀ β : graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep, alg_hom_rename dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (not_indep_x β.1.1).2
  obtain ⟨hε0, epsilon_minus_one_mem, epsilon_bound_poly, h_eps_mul_le⟩ := E.pair_correlation_complexity.epsilon_bound_polynomial_property.2 (E.pair_correlation_complexity.count_in_set dep) k hk
  obtain ⟨hA1, hN, hAF, h_boolean_weight, sigma_2⟩ := hnum (E.pair_correlation_complexity.count_in_set dep) n k hb1 hn1 hk
  obtain ⟨hA, frame_derivative_formula, par⟩ := E.pair_correlation_complexity.trivial_parameter_existence_with_volume (graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep) (alg_hom_rename dep) n
    (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k) hε0 epsilon_bound_poly hn1 add_order_eq_n
  have core := construction_bound dep n k kernel_nonzero not_indep_x hk (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k) hε0 epsilon_minus_one_mem epsilon_bound_poly h_eps_mul_le
    (E.pair_correlation_complexity.sigma_bound (E.pair_correlation_complexity.count_in_set dep) n (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k))
    (E.pair_correlation_complexity.threshold_max_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) n (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k))
    (E.pair_correlation_complexity.scaled_product_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) n (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k))
    (E.pair_correlation_complexity.epsilon_factor (E.pair_correlation_complexity.count_in_set dep) n (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k)) hA frame_derivative_formula par
  have hmono : (E.pair_correlation_complexity.complexity_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) n k : ℝ) ≤ E.pair_correlation_complexity.diagonal_complexity k := by
    exact_mod_cast E.pair_correlation_complexity.monotonicity_complexity_bound _ _ _ _ _ _ h_dim_bound hn le_rfl
  refine ⟨⟨E.pair_correlation_complexity.sigma_bound (E.pair_correlation_complexity.count_in_set dep) n (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k), E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k, hA, hε0⟩,
    hAF.trans hmono, epsilon_minus_one_mem, ?_, ?_, ?_⟩
  · show E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k / E.pair_correlation_complexity.sigma_bound (E.pair_correlation_complexity.count_in_set dep) n (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.pair_correlation_complexity.diagonal_complexity k : ℝ) *
      (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k / E.pair_correlation_complexity.sigma_bound (E.pair_correlation_complexity.count_in_set dep) n (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, h_complex_sign⟩ := core p W ζ ξ σ l Z w y hC hU hw ((sigma_2.trans hmono).trans hσ) hp
    refine ⟨?_, h_complex_sign⟩
    calc (1 : ℝ) ≤ E.pair_correlation_complexity.complexity_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) n k *
          (E.pair_correlation_complexity.scaled_product_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) n (E.pair_correlation_complexity.epsilon_bound_pair_correlation_complexity (E.pair_correlation_complexity.count_in_set dep) k) / 2) := h_boolean_weight
      _ ≤ E.pair_correlation_complexity.diagonal_complexity k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end bounded_height_framework.algebraic_number_theory_minkowski.hypothesis_bundle_cocycle_weight_difference.main_theorem_framework
