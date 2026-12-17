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

abbrev transcendental_extension_transcendental_valuation_approximation_2 (Λ : chain_threshold_structure K) (M : finite_strict_complete_distance.{0} K) := step_function_structure_entropy_decomposition_determinant (type_c Λ M)

namespace transcendental_extension_transcendental_valuation_approximation_2
def ef (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M) (s : OnePoint K) : M.F := step_function_structure_entropy_decomposition_determinant.ball_map (type_c.ev s) (type_c.x1_val_eq s) (type_c.top_eval_is_top_complete_lattice_valuation_rank_2 s) ξ
theorem sub_unit_val_preserved (S : M.Sub Unit) : val (type_c.card_le_pow_self Λ S) = val S := rfl
def card_le_pow_self (Λ : chain_threshold_structure K) (z : M.F) : transcendental_extension_transcendental_valuation_approximation_2 Λ M :=
  step_function_structure_entropy_decomposition_determinant.ball_map (⟨type_c.card_le_pow_self Λ, OrderHomClass.mono (type_c.unit_submodule_bounded_lattice_hom Λ M)⟩ : M.Sub Unit →o type_c Λ M) sub_unit_val_preserved type_c.unit_submodule_map_top z
def congruence_bound (s : OnePoint K) (z : M.F) (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M) : ℝ := step_function_structure_entropy_decomposition_determinant.degree_integral_orthogonal_pair_lattice_steps (type_c.congruence_bound s z) ξ
def martingale_total_integral (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M) : ℝ≥0∞ := ∫⁻ a, type_c.sup_value (ξ.step a)
def martingale_integrable (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M) : Prop := ξ.martingale_total_integral ≠ ∞
def sup_value (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M) : ℝ := ξ.martingale_total_integral.toReal
def filtered_ring_structure_witt_verschiebung_filtration (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M) : ℝ := ∑ v ∈ N, congruence_bound v (z v) ξ - ξ.sup_value
def hom {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M) : transcendental_extension_transcendental_valuation_approximation_2 Λ N :=
  step_function_structure_entropy_decomposition_determinant.ball_map (type_c.hom φ hφ) (type_c.hom_preserves_val_complete_lattice_valuation_rank_2 φ hφ) (type_c.hom_maps_top_to_top φ hφ) ξ
def F_gl_action_compat [DecidableEq K] (γ : GL (Fin 2) K) (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M) : transcendental_extension_transcendental_valuation_approximation_2 Λ M :=
  step_function_structure_entropy_decomposition_determinant.ball_map (type_c.F_gl_action_compat γ).toOrderEmbedding.toOrderHom (type_c.scalar_twist_preserves_val γ) (type_c.F_gl_action_compat γ).map_top ξ
def iterated_frobenius (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M) : transcendental_extension_transcendental_valuation_approximation_2 Λ M := step_function_structure_entropy_decomposition_determinant.ball_map type_c.iterated_frobenius.toOrderEmbedding.toOrderHom type_c.shift_or_preserves_val type_c.iterated_frobenius.map_top ξ
def map_gen_x {N : finite_strict_complete_distance.{0} K} (d : finite_strict_complete_distance.submodule_morphism M N) (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M) : transcendental_extension_transcendental_valuation_approximation_2 Λ N :=
  step_function_structure_entropy_decomposition_determinant.ball_map (type_c.map_gen_x d) (type_c.chosen_map_preserves_val d) (type_c.chosen_map_sends_top_to_top d) ξ
end transcendental_extension_transcendental_valuation_approximation_2
theorem step_function_structure_matrix_step_filtration_foundations.chain_rule_gen (c : step_function_structure_matrix_step_filtration_foundations M) (Λ : chain_threshold_structure K) (f : ℕ) : step_function_props fun a => type_c.gen Λ f (c.step a) (c.deg a) := by
  have const : ∀ a S, c.step a = integral_element_structure.const S → type_c.gen Λ f (c.step a) (c.deg a) = type_c.card_le_pow_self Λ S := fun a S h =>
    type_c.ext fun s => (congrArg (fun 𝔟 => integral_element_structure.at 𝔟 Λ f s) h).trans (integral_element_structure.const_eval_eq S _)
  refine step_function_props.bounded_monotone_is_lipschitz (fun a b h s => integral_element_structure.valuation_monotone_in_basis (c.anti h) _) (fun a => ?_)
    (c.low.imp fun a h => (const a _ h).trans type_c.unit_submodule_map_top) (c.high.imp fun a h => (const a _ h).trans type_c.unit_submodule_map_bot)
  obtain ⟨ε, hε, h⟩ := c.left a
  exact ⟨ε, hε, fun b hb => type_c.ext fun s => congrArg (fun 𝔟 => integral_element_structure.at 𝔟 Λ f s) (h b hb)⟩
def step_function_structure_matrix_step_filtration_foundations.martingale_from_chain (c : step_function_structure_matrix_step_filtration_foundations M) (Λ : chain_threshold_structure K) (f : ℕ) : transcendental_extension_transcendental_valuation_approximation_2 Λ M := (c.chain_rule_gen Λ f).to_module_map

end matrix_step_filtration_foundations
end entropy_decomposition_determinant
