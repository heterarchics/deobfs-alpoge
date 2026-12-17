module

public import Proofs.lattice_homomorphism

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

abbrev martingale_type_via_monotone_linear_growth (Λ : chain_threshold_structure K) (M : finite_strict_complete_distance.{0} K) := step_function_structure_entropy_decomposition_determinant (iteration_data Λ M)

namespace martingale_type_via_monotone_linear_growth
def ef (ξ : martingale_type_via_monotone_linear_growth Λ M) (s : OnePoint K) : M.F := step_function_structure_entropy_decomposition_determinant.ball_map (iteration_data.ev s) (iteration_data.x1_val_eq s) (iteration_data.top_eval_is_top_complete_lattice_valuation_rank_2 s) ξ
theorem sub_unit_val_preserved (S : M.Sub Unit) : val (iteration_data.const_nat_is_pred Λ S) = val S := rfl
def const_nat_is_pred (Λ : chain_threshold_structure K) (z : M.F) : martingale_type_via_monotone_linear_growth Λ M :=
  step_function_structure_entropy_decomposition_determinant.ball_map (⟨iteration_data.const_nat_is_pred Λ, OrderHomClass.mono (iteration_data.unit_submodule_bounded_lattice_hom Λ M)⟩ : M.Sub Unit →o iteration_data Λ M) sub_unit_val_preserved iteration_data.unit_submodule_map_top z
def congruence_bound (s : OnePoint K) (z : M.F) (ξ : martingale_type_via_monotone_linear_growth Λ M) : ℝ := step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps (iteration_data.congruence_bound s z) ξ
def matrix_entries_are_polynomials_of_bounded_degree (ξ : martingale_type_via_monotone_linear_growth Λ M) : ℝ≥0∞ := ∫⁻ a, iteration_data.bound_sum_involving_T6 (ξ.step a)
def martingale_integrable (ξ : martingale_type_via_monotone_linear_growth Λ M) : Prop := ξ.matrix_entries_are_polynomials_of_bounded_degree ≠ ∞
def bound_sum_involving_T6 (ξ : martingale_type_via_monotone_linear_growth Λ M) : ℝ := ξ.matrix_entries_are_polynomials_of_bounded_degree.toReal
def filtered_ring_structure_witt_verschiebung_filtration (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (ξ : martingale_type_via_monotone_linear_growth Λ M) : ℝ := ∑ v ∈ N, congruence_bound v (z v) ξ - ξ.bound_sum_involving_T6
def hom {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.r_log_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.r_log_bound A) (ξ : martingale_type_via_monotone_linear_growth Λ M) : martingale_type_via_monotone_linear_growth Λ N :=
  step_function_structure_entropy_decomposition_determinant.ball_map (iteration_data.hom φ hφ) (iteration_data.hom_preserves_val_complete_lattice_valuation_rank_2 φ hφ) (iteration_data.hom_maps_top_to_top φ hφ) ξ
def F_gl_action_compat [DecidableEq K] (γ : GL (Fin 2) K) (ξ : martingale_type_via_monotone_linear_growth Λ M) : martingale_type_via_monotone_linear_growth Λ M :=
  step_function_structure_entropy_decomposition_determinant.ball_map (iteration_data.F_gl_action_compat γ).toOrderEmbedding.toOrderHom (iteration_data.scalar_twist_preserves_val γ) (iteration_data.F_gl_action_compat γ).map_top ξ
def iterated_frobenius (ξ : martingale_type_via_monotone_linear_growth Λ M) : martingale_type_via_monotone_linear_growth Λ M := step_function_structure_entropy_decomposition_determinant.ball_map iteration_data.iterated_frobenius.toOrderEmbedding.toOrderHom iteration_data.shift_or_preserves_val iteration_data.iterated_frobenius.map_top ξ
def map_gen_x {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M N) (ξ : martingale_type_via_monotone_linear_growth Λ M) : martingale_type_via_monotone_linear_growth Λ N :=
  step_function_structure_entropy_decomposition_determinant.ball_map (iteration_data.map_gen_x d) (iteration_data.chosen_map_preserves_val d) (iteration_data.chosen_map_sends_top_to_top d) ξ
end martingale_type_via_monotone_linear_growth
theorem step_function_structure_matrix_step_filtration_foundations.chain_rule_gen (c : step_function_structure_matrix_step_filtration_foundations M) (Λ : chain_threshold_structure K) (f : ℕ) : step_function_props fun a => iteration_data.gen Λ f (c.step a) (c.deg a) := by
  have const : ∀ a S, c.step a = integral_element_structure.const S → iteration_data.gen Λ f (c.step a) (c.deg a) = iteration_data.const_nat_is_pred Λ S := fun a S h =>
    iteration_data.ext fun s => (congrArg (fun 𝔟 => integral_element_structure.at 𝔟 Λ f s) h).trans (integral_element_structure.const_eval_eq S _)
  refine step_function_props.bounded_monotone_is_lipschitz (fun a b h s => integral_element_structure.valuation_monotone_in_basis (c.anti h) _) (fun a => ?_)
    (c.low.imp fun a h => (const a _ h).trans iteration_data.unit_submodule_map_top) (c.high.imp fun a h => (const a _ h).trans iteration_data.unit_submodule_map_bot)
  obtain ⟨ε, hε, h⟩ := c.left a
  exact ⟨ε, hε, fun b hb => iteration_data.ext fun s => congrArg (fun 𝔟 => integral_element_structure.at 𝔟 Λ f s) (h b hb)⟩
def step_function_structure_matrix_step_filtration_foundations.martingale_from_chain (c : step_function_structure_matrix_step_filtration_foundations M) (Λ : chain_threshold_structure K) (f : ℕ) : martingale_type_via_monotone_linear_growth Λ M := (c.chain_rule_gen Λ f).to_module_map

end matrix_step_filtration_foundations
end entropy_decomposition_determinant
